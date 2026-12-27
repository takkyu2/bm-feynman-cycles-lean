module

public import Cycles.Classes
public import Cycles.Outcome

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles.Rank

/- Adapted from the ranking, stick-breaking, and portmanteau arguments of
takkyu2/dilute-bh-permutation-lean (Apache-2.0). -/

section Rank

variable {L N k : ℕ}

def Valid (M : Pieces) := ∀ x ∈ M, 0 ≤ x

variable {M U : Pieces} {x y : ℝ}

theorem Valid.cons (h : Valid M) (hx : 0 ≤ x) : Valid (x ::ₘ M) := by
  intro z hz
  rcases Multiset.mem_cons.mp hz with rfl|hz
  · exact hx
  exact h _ hz

theorem valid_zero : Valid 0 := by simp [Valid]

theorem ranked_sum (M : Pieces) : HasSum (ranked M) M.sum := by
  suffices h : ∀ l : List ℝ, HasSum (fun i => l.getD i 0) l.sum by
    unfold ranked
    simpa only [← Multiset.sum_coe,Multiset.sort_eq] using h (M.sort (· ≥ ·))
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons,add_comm,← hasSum_nat_add_iff' 1]
    simpa using ih

theorem Valid.ranked_nn (h : Valid M) (i : ℕ) : 0 ≤ ranked M i := by
  have H : ∀ x ∈ M.sort (· ≥ ·), 0 ≤ x := by
    simpa only [Valid,← Multiset.mem_coe,Multiset.sort_eq] using h
  unfold ranked
  generalize M.sort (· ≥ ·) = l at H ⊢
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => exact H _ (by simp)
    | succ i => exact ih i (fun b hb => H b (by simp [hb]))

theorem ranked_gt (hx : 0 ≤ x) (M : Pieces) (i : ℕ) :
    x < ranked M i ↔ i < (M.filter (x < ·)).card := by
  suffices h : ∀ (l : List ℝ), l.Pairwise (· ≥ ·) →
      ∀ j : ℕ, x < l.getD j 0 ↔ j < ((l : Pieces).filter (x < ·)).card by
    simpa only [ranked,Multiset.sort_eq] using
      h (M.sort (· ≥ ·)) (Multiset.pairwise_sort M _) i
  intro l hl
  induction l with
  | nil => simp [not_lt.mpr hx]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    intro j
    rw [show ((a :: l : List ℝ) : Pieces) = a ::ₘ (l : Pieces) by rfl]
    by_cases hax : x < a
    · rw [Multiset.filter_cons_of_pos _ hax, Multiset.card_cons]
      cases j with
      | zero => simp [hax]
      | succ j => simpa using ih hl j
    have he : (l : Pieces).filter (x < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun b hb => not_lt.mpr ((ha b hb).trans (le_of_not_gt hax))
    rw [Multiset.filter_cons_of_neg _ hax,he]
    cases j with
    | zero => simp [hax]
    | succ j => simpa [he] using ih hl j

theorem ranked_order (hu : Valid U)
    (h : ∀ t : ℝ, 0 ≤ t → (M.filter (t < ·)).card ≤ (U.filter (t < ·)).card)
    (i : ℕ) : ranked M i ≤ ranked U i := by
  by_contra! he
  have hn := hu.ranked_nn i
  exact (lt_irrefl _) ((ranked_gt hn U i).mpr
    (lt_of_lt_of_le ((ranked_gt hn M i).mp he) (h _ hn)))

theorem ranked_mono (hu : Valid U) (hle : M ≤ U) (i : ℕ) :
    ranked M i ≤ ranked U i :=
  ranked_order hu (fun _ _ => Multiset.card_le_card (Multiset.filter_le_filter _ hle)) i

theorem Valid.replace (hm : Valid M) (hy : 0 ≤ y) (hxy : x ≤ y) (i : ℕ) :
    ranked (x ::ₘ M) i ≤ ranked (y ::ₘ M) i := by
  refine ranked_order (hm.cons hy) ?_ i
  intro t _
  by_cases h : t < x
  · simp [Multiset.filter_cons_of_pos _ h,Multiset.filter_cons_of_pos _ (h.trans_le hxy)]
  rw [Multiset.filter_cons_of_neg _ h]
  exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _))

theorem Valid.add_zero (hm : Valid M) : ranked (0 ::ₘ M) = ranked M := by
  funext i
  refine le_antisymm (ranked_order hm ?_ i)
    (ranked_mono (hm.cons le_rfl) (Multiset.le_cons_self _ _) i)
  intro t ht
  rw [Multiset.filter_cons_of_neg _ (not_lt.mpr ht)]

end Rank

section Masses

variable {L N k : ℕ}

variable {M U : Pieces} {x y : ℝ}

theorem sortMass_apply (M : Pieces) (i : ℕ) : sortMass M i = ranked M i := by
  have h : Memℓp (ranked M) 1 := by
    rw [memℓp_gen_iff (by simp)]
    simpa using (ranked_sum M).summable.norm
  rw [sortMass,pack,dite_eq_left h]

theorem norm_masses (v : Masses) : ‖v‖ = ∑' i, |v i| := by
  simpa using lp.norm_eq_tsum_rpow (by simp) v

theorem Valid.norm (h : Valid M) : ‖sortMass M‖ = M.sum := by
  rw [norm_masses]
  simpa only [sortMass_apply,abs_of_nonneg (h.ranked_nn _)] using
    (show (∑' i, |ranked M i|) = M.sum from by
      simp_rw [abs_of_nonneg (h.ranked_nn _)]
      exact (ranked_sum M).tsum_eq)

theorem dist_ranked_of_le (h : ∀ i, ranked M i ≤ ranked U i) :
    dist (sortMass U) (sortMass M) = U.sum - M.sum := by
  rw [dist_eq_norm,norm_masses,lp.coeFn_sub]
  simp_rw [Pi.sub_apply,sortMass_apply,abs_of_nonneg (sub_nonneg.mpr (h _))]
  exact ((ranked_sum U).sub (ranked_sum M)).tsum_eq

theorem Valid.dist_of_le (hu : Valid U) (h : M ≤ U) :
    dist (sortMass U) (sortMass M) = U.sum - M.sum :=
  dist_ranked_of_le (ranked_mono hu h)

theorem Valid.dist_cons (hm : Valid M) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (sortMass (x ::ₘ M)) (sortMass (y ::ₘ M)) = |x-y| := by
  rcases le_total x y with h|h
  · rw [dist_comm,dist_ranked_of_le (hm.replace hy h),abs_of_nonpos (sub_nonpos.mpr h)]
    simp
  rw [dist_ranked_of_le (hm.replace hx h),abs_of_nonneg (sub_nonneg.mpr h)]
  simp

theorem Valid.add {U : Pieces} (hm : Valid M) (hu : Valid U) : Valid (M+U) := by
  intro a ha
  exact (Multiset.mem_add.mp ha).elim (hm a) (hu a)

theorem valid_lengths (hx : 0 ≤ x) (M : Shape) : Valid (lengths x M) := by
  intro z hz
  unfold lengths at hz
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hz
  exact mul_nonneg (Nat.cast_nonneg _) hx

theorem sum_lengths (x : ℝ) (M : Shape) : (lengths x M).sum = M.sum * x := by
  induction M using Multiset.induction_on with
  | empty => simp [lengths]
  | cons a M ih => simp [lengths] at ih ⊢;rw [ih,add_mul]

theorem lengths_scale_le (M : Shape) (hx : 0 ≤ x) (h : x ≤ y) (i : ℕ) :
    ranked (lengths x M) i ≤ ranked (lengths y M) i := by
  refine ranked_order (valid_lengths (hx.trans h) M) ?_ i
  intro t _
  induction M using Multiset.induction_on with
  | empty => simp [lengths]
  | cons j M ih =>
    unfold lengths at ih ⊢
    rw [Multiset.map_cons,Multiset.map_cons]
    by_cases ht : t < j*x
    · have hj := ht.trans_le (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j))
      rw [Multiset.filter_cons_of_pos _ ht,Multiset.filter_cons_of_pos _ hj,
        Multiset.card_cons,Multiset.card_cons]
      exact Nat.succ_le_succ ih
    rw [Multiset.filter_cons_of_neg _ ht]
    exact ih.trans (Multiset.card_le_card
      (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _)))

theorem larger_cons (hxy : x ≤ y) {t : ℝ}
    (h : (M.filter (t < ·)).card ≤ (U.filter (t < ·)).card) :
    ((x ::ₘ M).filter (t < ·)).card ≤ ((y ::ₘ U).filter (t < ·)).card := by
  by_cases ht : t < x
  · rw [Multiset.filter_cons_of_pos _ ht, Multiset.filter_cons_of_pos _ (ht.trans_le hxy),
      Multiset.card_cons, Multiset.card_cons]
    exact Nat.succ_le_succ h
  rw [Multiset.filter_cons_of_neg _ ht]
  exact h.trans (Multiset.card_le_card
    (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _)))

end Masses

section Draws

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

instance : IsProbabilityMeasure uniforms := by unfold uniforms;infer_instance

def prepend (w : I × Draws) : Draws
  | 0 => w.1
  | i+1 => w.2 i

theorem prepend_cont : Continuous prepend := by
  apply continuous_pi
  intro i
  cases i <;> simp only [prepend] <;> fun_prop

theorem prepend_map : ((MeasureTheory.volume : Measure I).prod uniforms).map prepend = uniforms := by
  apply Measure.eq_infinitePi
  intro s t ht
  let v := (s.erase 0).image Nat.pred
  have hv (i : ℕ) : i ∈ v ↔ i+1 ∈ s := by
    simp only [v,mem_image,mem_erase]
    constructor
    · rintro ⟨j,⟨h,hj⟩,rfl⟩
      rwa [show j.pred + 1 = j from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h)]
    exact fun h => ⟨i+1,⟨by omega,h⟩,rfl⟩
  have he : prepend ⁻¹' ((s : Set ℕ).pi t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ ((v : Set ℕ).pi (fun i => t (i+1))) := by
    ext ⟨x,w⟩
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,mem_coe,hv]
    constructor
    · intro h
      refine ⟨?_,fun i hi => h (i+1) hi⟩
      split
      · exact h 0 ‹_›
      exact Set.mem_univ _
    rintro ⟨h0,h⟩ (_|i) hi
    · rw [ite_eq_left hi] at h0
      exact h0
    exact h i hi
  rw [Measure.map_apply prepend_cont.measurable (MeasurableSet.pi s.countable_toSet
    (fun i _ => ht i)),he,Measure.prod_prod]
  have hv' : v.image Nat.succ = s.erase 0 := by
    ext j
    cases j <;> simp [hv]
  have hp : uniforms ((v : Set ℕ).pi (fun i => t (i+1))) =
      ∏ i ∈ s.erase 0, MeasureTheory.volume (t i) := by
    rw [uniforms,Measure.infinitePi_pi _ (fun i _ => ht _),← hv',
      prod_image (Function.Injective.injOn Nat.succ_injective)]
  rw [hp]
  split
  · exact mul_prod_erase s (fun i => MeasureTheory.volume (t i)) ‹_›
  rw [erase_eq_of_notMem ‹_›,measure_univ,one_mul]

theorem head_integral {f : Draws → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂uniforms = ∫ x : I, ∫ u, f (prepend (x,u)) ∂uniforms := by
  conv_lhs => rw [← prepend_map]
  rw [integral_map prepend_cont.measurable.aemeasurable
    hf.aestronglyMeasurable]
  exact integral_prod (f ∘ prepend) ((hf.comp prepend_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

end Draws

section Bins

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

theorem sum_begin_one (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 n, f j = ∑ i ∈ range n, f (i+1) := by
  rw [show Icc 1 n = Ico 1 (n+1) by ext; simp,sum_Ico_eq_sum_range]
  simp [add_comm 1]

theorem bin_compare {n : ℕ} (hn : 0 < n) (g B : ℕ → ℝ) {F : I → ℝ} (hc : Continuous F)
    (h : ∀ j ∈ Icc 1 n, ∀ t : I, |(j:ℝ)-n*(t:ℝ)| ≤ 1 → |g j - F t| ≤ B j) :
    |(∑ j ∈ Icc 1 n, g j) - n * ∫ t, F t| ≤ ∑ j ∈ Icc 1 n, B j := by
  let f := fun x => F (Set.projIcc 0 1 zero_le_one x)
  let a (i : ℕ) := (i:ℝ) / n
  have hf : Continuous f := hc.comp continuous_projIcc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : ∫ t : I, F t = ∫ x in a 0..a n, f x := by
    have he : F = fun t : I => f t := by
      funext t;unfold f;rw [Set.projIcc_of_mem _ t.property]
    conv_lhs => rw [he]
    rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
      show a 0 = 0 by simp [a],show a n = 1 by exact div_self hn'.ne',
      intervalIntegral.integral_of_le zero_le_one]
  rw [hi,← intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _),
    sum_begin_one,sum_begin_one,mul_sum,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
  have hin := mem_range.mp hi
  have hj : ((i+1:ℕ):ℝ) ≤ n := by exact_mod_cast hin
  have hw : a (i+1) - a i = 1 / (n:ℝ) := by simp [a,add_div]
  have hab : a i ≤ a (i+1) := sub_nonneg.mp (by rw [hw];positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i+1))
    (C := B (i+1)) (f := fun x => g (i+1) - f x) (by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have h0 : 0 ≤ x := le_trans (by unfold a;positivity) hx.1.le
      have h1 : x ≤ 1 := hx.2.trans ((div_le_one hn').mpr hj)
      rw [Real.norm_eq_abs]
      unfold f
      rw [Set.projIcc_of_mem _ ⟨h0,h1⟩]
      apply h _ (mem_Icc.mpr ⟨by omega,hin⟩)
      change |((i+1:ℕ):ℝ) - n*x| ≤ 1
      have hl := (div_lt_iff₀ hn').mp hx.1
      have hr := (le_div_iff₀ hn').mp hx.2
      rw [abs_le]
      push_cast at hr ⊢
      constructor <;> linarith)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,hw,
    abs_of_pos (show 0 < 1/(n:ℝ) by positivity)] at hI
  have H := mul_le_mul_of_nonneg_left hI hn'.le
  rw [← abs_of_pos hn',← abs_mul,abs_of_pos hn'] at H
  convert H using 2 <;> field_simp

end Bins

section Sticks

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

theorem sticks_zero (x : ℝ) (u : Draws) : sticks 0 x u = 0 := rfl

theorem sticks_succ (k : ℕ) (x : ℝ) (u : Draws) :
    sticks (k+1) x u = (x*(u 0:ℝ)) ::ₘ sticks k (x*(1-(u 0:ℝ))) (laterDraws u) := rfl

variable {x y : ℝ} {M : Pieces}

theorem remainder_nonneg (u : I) : 0 ≤ 1 - (u:ℝ) := sub_nonneg.mpr u.property.2

theorem valid_sticks (k : ℕ) (hx : 0 ≤ x) (u : Draws) : Valid (sticks k x u) := by
  induction k generalizing x u with
  | zero => exact valid_zero
  | succ k ih =>
    exact (ih (mul_nonneg hx (remainder_nonneg _)) (laterDraws u)).cons
      (mul_nonneg hx (u 0).property.1)

theorem sticks_mono (x : ℝ) (u : Draws) : Monotone (fun k => sticks k x u) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing x u with
  | zero => simp [sticks_zero]
  | succ k ih =>
    exact Multiset.cons_le_cons _ (ih _ _)

theorem sticks_amount (k : ℕ) (hx : 0 ≤ x) (u : Draws) : (sticks k x u).sum ≤ x := by
  induction k generalizing x u with
  | zero => simpa [sticks_zero]
  | succ k ih =>
    rw [sticks_succ,Multiset.sum_cons]
    linarith only [ih (mul_nonneg hx (remainder_nonneg (u 0))) (laterDraws u)]

theorem sticks_grow (k : ℕ) (h : x ≤ y) (u : Draws) :
    (sticks k y u).sum - (sticks k x u).sum ≤ y-x := by
  induction k generalizing x y u with
  | zero => simpa [sticks_zero]
  | succ k ih =>
    simp only [sticks_succ,Multiset.sum_cons]
    linarith only [ih (mul_le_mul_of_nonneg_right h (remainder_nonneg (u 0))) (laterDraws u)]

theorem sticks_count (k : ℕ) (h : x ≤ y) (u : Draws) (t : ℝ) :
    ((sticks k x u).filter (t < ·)).card ≤ ((sticks k y u).filter (t < ·)).card := by
  induction k generalizing x y u with
  | zero => simp [sticks_zero]
  | succ k ih =>
    exact larger_cons (mul_le_mul_of_nonneg_right h (u 0).property.1)
      (ih (mul_le_mul_of_nonneg_right h (remainder_nonneg (u 0))) (laterDraws u))

theorem dist_sticks_le (k : ℕ) (hm : Valid M) (hy : 0 ≤ y) (h : x ≤ y) (u : Draws) :
    dist (sortMass (M + sticks k x u)) (sortMass (M + sticks k y u)) ≤ y-x := by
  rw [dist_comm,dist_ranked_of_le,Multiset.sum_add,Multiset.sum_add]
  · linarith only [sticks_grow k h u]
  exact ranked_order (hm.add (valid_sticks k hy u)) (fun t _ => by
    simp only [Multiset.filter_add, Multiset.card_add]
    exact Nat.add_le_add_left (sticks_count k h u t) _)

theorem dist_sticks (k : ℕ) (hm : Valid M) (hx : 0 ≤ x) (hy : 0 ≤ y) (u : Draws) :
    dist (sortMass (M + sticks k x u)) (sortMass (M + sticks k y u)) ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact dist_sticks_le k hm hy h u
  rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact dist_sticks_le k hm hx h u

theorem sticks_cont {α : Type} [TopologicalSpace α] {a : α → ℝ} {v : α → Draws}
    (k : ℕ) (hm : Valid M) (ha : Continuous a) (hn : ∀ s, 0 ≤ a s) (hv : Continuous v) :
    Continuous (fun s => sortMass (M + sticks k (a s) (v s))) := by
  induction k generalizing M a v with
  | zero => simp [sticks_zero,continuous_const]
  | succ k ih =>
    let p := fun s => a s * (v s 0:ℝ)
    let b := fun s => a s * (1-(v s 0:ℝ))
    have hp (s) : 0 ≤ p s := mul_nonneg (hn s) (v s 0).property.1
    have hb (s) : 0 ≤ b s := mul_nonneg (hn s) (remainder_nonneg _)
    have hc : Continuous p := by unfold p; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro z
    have hi := ih (hm.cons (hp z)) (by unfold b;fun_prop) hb
      (show Continuous (fun s => laterDraws (v s)) by unfold laterDraws;fun_prop)
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz := (tendsto_iff_dist_tendsto_zero.mp (hi.tendsto z))
    have ht := (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto z)).add hz
    rw [zero_add] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg)
    intro s
    simp only [sticks_succ,Multiset.add_cons,Multiset.cons_add]
    refine (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
    rw [Real.dist_eq]
    exact ((hm.add (valid_sticks k (hb s) _)).dist_cons (hp s) (hp z)).le

end Sticks

section PD

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

theorem gem_cont (k : ℕ) : Continuous (gem k) := by
  unfold gem
  simpa only [zero_add,id_eq] using sticks_cont k valid_zero (continuous_const (y := (1:ℝ)))
    (fun _ => zero_le_one) (continuous_id (X := Draws))

theorem gem_dist {j k : ℕ} (h : j ≤ k) (u : Draws) :
    dist (gem k u) (gem j u) = ‖gem k u‖ - ‖gem j u‖ := by
  unfold gem
  rw [(valid_sticks k zero_le_one u).dist_of_le (sticks_mono 1 u h),
    (valid_sticks k zero_le_one u).norm,(valid_sticks j zero_le_one u).norm]

theorem gem_mono (u : Draws) : Monotone (fun k => ‖gem k u‖) :=
  fun _ _ h => sub_nonneg.mp (by rw [← gem_dist h];exact dist_nonneg)

theorem gem_limit (u : Draws) : Tendsto (fun k => gem k u) atTop (𝓝 (pd u)) := by
  have hb : BddAbove (Set.range fun k => ‖gem k u‖) := by
    refine ⟨1,?_⟩
    rintro _ ⟨k,rfl⟩
    change ‖sortMass (sticks k 1 u)‖ ≤ 1
    rw [(valid_sticks k zero_le_one u).norm]
    exact sticks_amount k zero_le_one u
  have h := tendsto_atTop_ciSup (gem_mono u) hb
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0 (fun i => (⨆ k, ‖gem k u‖) - ‖gem i u‖) ?_
    (by simpa using (tendsto_const_nhds (x := ⨆ k, ‖gem k u‖)).sub h)
  intro n m i hn hm
  rcases le_total n m with h'|h'
  · rw [dist_comm,gem_dist h']
    exact sub_le_sub (le_ciSup hb m) (gem_mono u hn)
  rw [gem_dist h']
  exact sub_le_sub (le_ciSup hb n) (gem_mono u hm)

theorem pd_measurable : Measurable pd :=
  measurable_of_tendsto_metrizable (fun i => (gem_cont i).measurable)
    (tendsto_pi_nhds.mpr gem_limit)

structure UnitTest (f : Masses → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  lo : ∀ x, 0 ≤ f x
  hi : ∀ x, f x ≤ 1
  lip : ∀ x y, |f x - f y| ≤ C * dist x y

namespace UnitTest

variable {f : Masses → ℝ} {C : ℝ} (hf : UnitTest f C)
include hf

theorem cont : Continuous f := by
  have h : LipschitzWith ⟨C,hf.nn⟩ f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq];exact hf.lip x y
  exact h.continuous

theorem gem_integral : Tendsto (fun k => ∫ u, f (gem k u) ∂uniforms) atTop (𝓝 (PDmean f)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => (hf.cont.comp (gem_cont k)).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (hf.lo _)]
    exact hf.hi _
  exact (hf.cont.tendsto _).comp (gem_limit u)

theorem PDmem : PDmean f ∈ Set.Icc (0:ℝ) 1 := by
  refine isClosed_Icc.mem_of_tendsto hf.gem_integral (Eventually.of_forall fun k => ?_)
  constructor
  · exact integral_nonneg fun _ => hf.lo _
  have h := integral_mono (μ := uniforms)
    ((hf.cont.comp (gem_cont k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (1:ℝ)) (fun u => hf.hi _)
  simpa using h

end UnitTest

end PD

section FirstStick

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

def trial (f : Masses → ℝ) (M : Pieces) (k : ℕ) (x : ℝ) (u : Draws) :=
  f (sortMass (M + sticks k x u))

def stickMean (f : Masses → ℝ) (M : Pieces) (k : ℕ) (x : ℝ) :=
  ∫ u, trial f M k x u ∂uniforms

theorem cond_cont {F : Draws → ℝ} (hc : Continuous F) :
    Continuous (fun t : I => ∫ u, F (prepend (t,u)) ∂uniforms) := by
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := uniforms) (f := fun t u => F (prepend (t,u))) (hc.comp prepend_cont) isCompact_univ

theorem draw_compare {F G : Draws → ℝ} {x : ℝ} (hf : Continuous F) (hg : Continuous G)
    (h : ∀ u, |F u - G u| ≤ x) :
    |(∫ u, F u ∂uniforms) - ∫ u, G u ∂uniforms| ≤ x := by
  have h1 := hf.integrable_of_hasCompactSupport (μ := uniforms) (HasCompactSupport.of_compactSpace _)
  have h2 := hg.integrable_of_hasCompactSupport (μ := uniforms) (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub h1 h2]
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (h1.sub h2).abs (integrable_const x) h

variable {f : Masses → ℝ} {C x a : ℝ} {M : Pieces} (hf : UnitTest f C)
include hf

theorem trial_cont (hm : Valid M) (k : ℕ) (hx : 0 ≤ x) : Continuous (trial f M k x) :=
  hf.cont.comp (sticks_cont k hm continuous_const (fun _ => hx) continuous_id)

theorem first_stick (hm : Valid M) (ha : 0 ≤ a) (k : ℕ) {n j : ℕ} (hj : j ≤ n) (t : I)
    (ht : |(j:ℝ) - n*(t:ℝ)| ≤ 1) :
    |stickMean f (j*a ::ₘ M) k ((n-j:ℕ)*a) -
      ∫ u, trial f M (k+1) (n*a) (prepend (t,u)) ∂uniforms| ≤ C * (2*a) := by
  have hj' := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha
  have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
  have ht' := mul_nonneg hn' t.property.1
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n-j)) ha
  have h2 := mul_nonneg hn' (remainder_nonneg t)
  apply draw_compare (trial_cont hf (hm.cons hj') k h1)
    ((trial_cont hf hm (k+1) hn').comp (prepend_cont.comp (continuous_const.prodMk continuous_id)))
  intro u
  apply (hf.lip _ _).trans
  apply mul_le_mul_of_nonneg_left _ hf.nn
  let U := sticks k ((n-j:ℕ)*a) u
  let V := sticks k (n*a*(1-(t:ℝ))) u
  change dist (sortMass ((j*a ::ₘ M) + U))
    (sortMass (M + (n*a*(t:ℝ) ::ₘ V))) ≤ 2*a
  rw [Multiset.add_cons,← Multiset.cons_add]
  refine (dist_triangle _ (sortMass ((j*a ::ₘ M)+V)) _).trans ?_
  have he := dist_sticks k (hm.cons hj') h1 h2 u
  refine (add_le_add he (le_of_eq (by
    rw [Multiset.cons_add,Multiset.cons_add,(hm.add (valid_sticks k h2 u)).dist_cons hj' ht'] :
    dist (sortMass ((j*a ::ₘ M) + V)) (sortMass ((n*a*(t:ℝ) ::ₘ M) + V)) =
      |j*a - n*a*(t:ℝ)|))).trans ?_
  rw [Nat.cast_sub hj,show ((n:ℝ)-j)*a - n*a*(1-(t:ℝ)) = -((j-n*(t:ℝ))*a) by ring,
    show j*a - n*a*(t:ℝ) = (j-n*(t:ℝ))*a by ring,abs_neg,abs_mul,abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_right ht ha]

end FirstStick

section StickError

variable {L N k : ℕ}

open MeasureTheory
open scoped unitInterval

theorem residual_sum (n : ℕ) :
    ∑ j ∈ Icc 1 n, ((n-j:ℕ):ℝ) ≤ (n:ℝ)*n/2 := by
  rw [sum_begin_one]
  have he : (∑ j ∈ range n, ((n-(j+1):ℕ):ℝ)) = ∑ j ∈ range n, (j:ℝ) := by
    conv_rhs => rw [← sum_range_reflect _ n]
    exact sum_congr rfl fun j _ => by rw [show n-(j+1)=n-1-j by omega]
  rw [he]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [← Nat.cast_sum]
  exact_mod_cast (sum_range_id_mul_two n).le.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

def cutError (C a : ℝ) (k n : ℕ) := C * a * (n * (1/2:ℝ)^k + 2*k)

theorem cutError_step {C a : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (k n : ℕ) :
    (∑ j ∈ Icc 1 n, (cutError C a k (n-j) + C * (2*a))) ≤ n * cutError C a (k+1) n := by
  unfold cutError
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,sum_const,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  have h := mul_le_mul_of_nonneg_left (residual_sum n)
    (show 0 ≤ C*a*(1/2:ℝ)^k by positivity)
  rw [pow_succ]
  linarith only [h]

def cycleMean (f : Masses → ℝ) (M : Pieces) (n : ℕ) (a : ℝ) :=
  E n (fun U => f (sortMass (M + lengths a U)))

theorem E_close {n : ℕ} {f g : Shape → ℝ} {c : ℝ}
    (h : ∀ U ∈ classes n, |f U - g U| ≤ c) : |E n f - E n g| ≤ c := by
  rw [← E_sub]
  exact (E_abs _ _).trans ((E_mono h).trans_eq (E_const n c))

variable {f : Masses → ℝ} {C a : ℝ} {M : Pieces} (hf : UnitTest f C)
include hf

theorem skipped (hm : Valid M) (ha : 0 ≤ a) (n : ℕ) :
    |cycleMean f M n a - f (sortMass M)| ≤ C*a*n := by
  conv_lhs => rhs;rw [← E_const n (f (sortMass M))]
  refine E_close fun U hu => (hf.lip _ _).trans ?_
  rw [(hm.add (valid_lengths ha U)).dist_of_le (Multiset.le_add_right _ _),
    Multiset.sum_add,sum_lengths,(mem_classes.mp hu).2]
  exact le_of_eq (by ring)

omit hf in
theorem sticks_empty (hm : Valid M) (k : ℕ) :
    stickMean f M k 0 = f (sortMass M) := by
  have h : trial f M k 0 = fun _ => f (sortMass M) := by
    funext u
    unfold trial
    apply congrArg f
    apply dist_le_zero.mp
    rw [(hm.add (valid_sticks k le_rfl u)).dist_of_le (Multiset.le_add_right _ _),
      Multiset.sum_add,add_sub_cancel_left]
    exact sticks_amount k le_rfl u
  simp [stickMean,h]

theorem stick_error (hm : Valid M) (ha : 0 ≤ a) (k n : ℕ) :
    |cycleMean f M n a - stickMean f M k (n*a)| ≤ cutError C a k n := by
  induction k generalizing M n with
  | zero => simpa [cutError,stickMean,trial,sticks_zero] using skipped hf hm ha n
  | succ k ih =>
    rcases eq_zero_or_pos n with rfl|hn
    · rw [Nat.cast_zero,zero_mul,sticks_empty (f := f) hm]
      refine (skipped hf hm ha 0).trans ?_
      have := hf.nn
      simp only [Nat.cast_zero,mul_zero];unfold cutError;positivity
    let g (j : ℕ) := cycleMean f (j*a ::ₘ M) (n-j) a
    let B (j : ℕ) := cutError C a k (n-j) + C*(2*a)
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
    have ht := trial_cont hf hm (k+1) (mul_nonneg hpos.le ha)
    have h : ∑ j ∈ Icc 1 n, g j = n * cycleMean f M n a := by
      rw [cycleMean,← first_length]
      simp only [g,cycleMean,lengths,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons]
    apply le_of_mul_le_mul_left _ hpos
    rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos,mul_sub,← h,stickMean,head_integral ht]
    refine (bin_compare hn g B (cond_cont ht) ?_).trans (cutError_step hf.nn ha _ _)
    intro j hj t ht'
    exact (abs_sub_le _ _ _).trans (add_le_add
      (ih (hm.cons (mul_nonneg (Nat.cast_nonneg j) ha)) (n-j))
      (first_stick hf hm ha k (mem_Icc.mp hj).2 t ht'))

end StickError

section UniformPD

variable {L N k : ℕ}

open MeasureTheory
variable {f : Masses → ℝ} {C : ℝ} {V U : Shape}

theorem insertion_dist (hv : V ∈ classes k) (hu : U ∈ classes (N-k)) (h : k < N) :
    dist (fractions N (V+U)) (fractions (N-k) U) ≤ 2*k*(N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd : 0 < ((N-k:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N-k)
  have he : (N:ℝ)⁻¹ ≤ ((N-k:ℕ):ℝ)⁻¹ :=
    inv_anti₀ hd (by exact_mod_cast Nat.sub_le N k)
  let a := (N:ℝ)⁻¹
  have ha : 0 ≤ a := (inv_pos.mpr hn).le
  have hs : lengths a U ≤ lengths a (V+U) :=
    Multiset.map_le_map (Multiset.le_add_left _ _)
  unfold fractions
  refine (dist_triangle _ (sortMass (lengths a U)) _).trans ?_
  rw [(valid_lengths ha (V+U)).dist_of_le hs,dist_comm (sortMass (lengths a U)),
    dist_ranked_of_le (lengths_scale_le U ha he)]
  simp only [sum_lengths,Multiset.sum_add,(mem_classes.mp hv).2,(mem_classes.mp hu).2,
    Nat.cast_add,mul_inv_cancel₀ hd.ne',a]
  rw [Nat.cast_sub h.le]
  field_simp
  exact le_of_eq (by ring)

namespace UnitTest
variable (hf : UnitTest f C)
include hf

theorem uniform_approx (k : ℕ) (hn : 0 < N) :
    |E N (fun M => f (fractions N M)) - ∫ u, f (gem k u) ∂uniforms| ≤
      C * (1/2:ℝ)^k + (2*C*k)*(N:ℝ)⁻¹ := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have h := stick_error hf valid_zero (inv_pos.mpr hp).le k N
  simp only [cycleMean,stickMean,trial,zero_add,mul_inv_cancel₀ hp.ne'] at h
  exact h.trans_eq (show cutError C (N:ℝ)⁻¹ k N = _ from by unfold cutError;field_simp)

theorem uniform_limit :
    Tendsto (fun n => E n (fun M => f (fractions n M))) atTop (𝓝 (PDmean f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨k,hk,hg⟩ := ((ht.eventually (eventually_lt_nhds (show 0 < ε/3 by positivity))).and
    (Metric.tendsto_nhds.mp hf.gem_integral (ε/3) (by positivity))).exists
  have hv := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2*C*k)
  rw [mul_zero] at hv
  filter_upwards [eventually_gt_atTop 0,hv.eventually
    (eventually_lt_nhds (show 0 < ε/3 by positivity))] with n hn hu
  rw [Real.dist_eq] at hg ⊢
  apply (abs_sub_le _ _ _).trans_lt
  exact (add_le_add_left (hf.uniform_approx k hn) _).trans_lt
    (by dsimp at hu hk;linarith only [hu,hk,hg])

theorem inserted_limit (hv : V ∈ classes k) :
    Tendsto (fun n => E (n-k) (fun U => f (fractions n (V+U)))) atTop (𝓝 (PDmean f)) := by
  have h := hf.uniform_limit.comp (tendsto_sub_atTop_nat k)
  have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C*(2*k))
  rw [mul_zero] at ht
  apply h.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [dist_comm,Real.dist_eq]
  apply E_close
  intro U hU
  exact (hf.lip _ _).trans ((mul_le_mul_of_nonneg_left (insertion_dist hv hU hn) hf.nn).trans_eq
    (mul_assoc _ _ _).symm)

end UnitTest

end UniformPD

section PDsupport

variable {L N k : ℕ}

open MeasureTheory

theorem pd_bound (u : Draws) : ‖pd u‖ ≤ 1 := by
  refine le_of_tendsto' (gem_limit u).norm fun k => ?_
  rw [gem,(valid_sticks k zero_le_one u).norm]
  exact sticks_amount k zero_le_one u

theorem coordinate_cont (i : ℕ) : Continuous (fun x : Masses => x i) := by
  suffices h : LipschitzWith 1 (fun x : Masses => x i) from h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  simpa only [lp.coeFn_sub,Pi.sub_apply] using lp.norm_apply_le_norm one_ne_zero (x-y) i

theorem pd_order (u : Draws) :
    (∀ i, 0 ≤ pd u i) ∧ Antitone (fun i => pd u i) := by
  have ht (i : ℕ) : Tendsto (fun k => gem k u i) atTop (𝓝 (pd u i)) :=
    ((coordinate_cont i).tendsto _).comp (gem_limit u)
  constructor
  · exact fun i => ge_of_tendsto' (ht i) fun k => by
      rw [gem,sortMass_apply];exact (valid_sticks k zero_le_one u).ranked_nn i
  intro i j h
  refine le_of_tendsto_of_tendsto' (ht j) (ht i) fun k => ?_
  simp only [gem,sortMass_apply]
  have hn := (valid_sticks k zero_le_one u).ranked_nn i
  by_contra! he
  exact lt_irrefl _ ((ranked_gt hn _ i).mpr (h.trans_lt ((ranked_gt hn _ j).mp he)))

theorem fractions_norm {M : Shape} (hm : M ∈ classes N) (hn : 0 < N) :
    ‖fractions N M‖ = 1 := by
  rw [fractions,(valid_lengths (by positivity) _).norm,sum_lengths,(mem_classes.mp hm).2]
  exact mul_inv_cancel₀ (by positivity)

theorem pd_normalized : ∀ᵐ u ∂uniforms, ‖pd u‖ = 1 := by
  let f := fun x : Masses => 1 - min ‖x‖ 1
  have ht : UnitTest f 1 := by
    refine ⟨zero_le_one,fun x => sub_nonneg.mpr (min_le_right _ _),
      fun x => sub_le_self _ (le_min (norm_nonneg _) zero_le_one),?_⟩
    intro x y
    unfold f
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    simpa only [Real.dist_eq,NNReal.coe_one] using
      (lipschitzWith_one_norm.min_const 1).dist_le_mul x y
  have h : PDmean f = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq ht.uniform_limit tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (E_congr (g := fun _ => 0) fun M hm => ?_).trans (E_const n 0)
    simp [f,fractions_norm hm hn]
  have hi : Integrable (fun u => f (pd u)) uniforms :=
    Integrable.of_bound (ht.cont.measurable.comp pd_measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg (ht.lo _)];exact ht.hi _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => ht.lo _) hi).mp h
  filter_upwards [he] with u hu
  change 1 - min ‖pd u‖ 1 = 0 at hu
  rw [min_eq_left (pd_bound u)] at hu
  exact (sub_eq_zero.mp hu).symm

end PDsupport

section Portmanteau

variable {L N k : ℕ}

open MeasureTheory

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure X} {f : X → ℝ}

theorem int_unit (hc : Continuous f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (μ : ProbabilityMeasure X) : Integrable f μ :=
  Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h x).1]; exact (h x).2)

theorem unit_criterion [Nonempty X] (h : ∀ (g : X → ℝ) (C : ℝ), Continuous g →
    (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → 0 ≤ C → (∀ x y, |g x - g y| ≤ C * dist x y) →
    Tendsto (fun n => ∫ x, g x ∂(ν n : Measure X)) atTop (𝓝 (∫ x, g x ∂(μ : Measure X)))) :
    Tendsto ν atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨B,hb⟩ ⟨L,hl⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  have hb' : 0 ≤ B := dist_nonneg.trans (hb z z)
  let a := 2*(B+1)
  let c := B-f z
  have ha : 0 < a := by unfold a;positivity
  let g (x) := (f x + c) / a
  have hc : Continuous g := (hl.continuous.add continuous_const).div_const _
  have hm (x) : g x ∈ Set.Icc (0:ℝ) 1 := by
    have hu := hb x z
    rw [Real.dist_eq,abs_le] at hu
    unfold g c
    exact ⟨div_nonneg (by linarith) ha.le,(div_le_one ha).mpr (by unfold a;linarith)⟩
  have hg (x y) : |g x - g y| ≤ (L:ℝ) / a * dist x y := by
    unfold g
    rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos ha,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by rw [← Real.dist_eq];exact hl.dist_le_mul _ _) ha.le
  have he (p : ProbabilityMeasure X) : (∫ x, g x ∂(p : Measure X))*a - c =
      ∫ x, f x ∂(p : Measure X) := by
    have hz : (∫ _ : X, c ∂(p : Measure X)) = c := by simp
    rw [← integral_mul_const,← hz]
    rw [← integral_sub ((int_unit hc hm p).mul_const _) (integrable_const _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp [g];rw [div_mul_cancel₀ _ ha.ne',add_sub_cancel_right]
  have ht := ((h g _ hc hm (by positivity) hg).mul_const a).sub_const c
  simp_rw [he] at ht
  exact ht

end Portmanteau

end Cycles.Rank
