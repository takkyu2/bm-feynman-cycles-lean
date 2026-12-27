module

public import Cycles.SpectralTransfer

@[expose] public section
noncomputable section

open Classical Finset Filter Topology

namespace Cycles

open Matrix

theorem probe_entries {L : ℕ} {r : ℝ} {p : Probe.Basis L} (hp : Probe.Valid r p)
    (a : Bool) (i j : State L) :
    Probe.Jentry p r a i j = Complex.I * (((p.2 i - p.2 j) * Probe.Pentry p a i j:ℝ):ℂ) ∧
    p.1.col i ⬝ᵥ contact L r a *ᵥ p.1.col i =
      2 * ∑ k, (p.2 k - p.2 i) * Probe.Pentry p a i k ^ 2 := by
  exact ⟨Probe.current_pair hp a i j,Probe.contact_pair hp a i⟩

theorem kubo_formula (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (a : Bool) {ν : ℝ} (hν : 0 < ν) :
    Probe.Valid r (Probe.chosen L r) ∧ 0 ≤ Probe.finite L t r a ν ∧
    ∀ p : Probe.Basis L, Probe.Valid r p →
      Probe.kubo p t r a ν = Probe.finite L t r a ν ∧
      Probe.finite L t r a ν = Probe.lehmann p t r a ν := by
  have hh (p : Probe.Basis L) (hp : Probe.Valid r p) :
      Probe.finite L t r a ν = Probe.lehmann p t r a ν := by
    rw [← Probe.independent hp t a hν,Probe.kubo_eq hp t a hν,Probe.value_eq]
  refine ⟨Probe.valid _ _,?_,fun p hp => ⟨Probe.independent hp t a hν,hh p hp⟩⟩
  rw [hh _ (Probe.valid _ _)]
  exact Probe.positive _ ht r a ν

theorem optical_limit {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun L => Probe.finite L (beta L) r a ν) atTop (𝓝 (Probe.F r a ν)) ∧
    Probe.F r a ν = Probe.F mu false ν := by
  rw [Probe.F_eq hr hr' a hν,Probe.F_eq (r:=mu) (by norm_num [mu]) (by norm_num [mu]) false hν]
  exact ⟨Probe.at_frequency hr hr' a hν,rfl⟩

theorem bm34 {r : ℝ} (hr : 1/2 < r) (hr' : r < 2/3) (a : Bool) :
    Tendsto (Probe.F r a) (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Probe.Drude r a = 0 ∧
    ∃ c C : ℝ, 0 < c ∧
      (∀ ν : ℝ, 0 < ν → ν ≤ 1 → c ≤ Probe.F r a ν/ν ∧ Probe.F r a ν/ν ≤ C) ∧
      c ≤ liminf (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ∧
      liminf (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ≤
        limsup (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ∧
      limsup (fun ν => Probe.F r a ν / ν) (𝓝[>] (0:ℝ)) ≤ C := by
  obtain ⟨c,hc,h⟩ := Probe.optical_bounds hr hr' a
  have hw : ∀ᶠ ν in 𝓝[>] (0:ℝ), 0 < ν ∧ ν < 1 := Ioo_mem_nhdsGT zero_lt_one
  have hl := hw.mono fun ν hν => (h ν hν.1 hν.2.le).1
  have hu := hw.mono fun ν hν => (h ν hν.1 hν.2.le).2
  have he : Tendsto (Probe.F r a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun ν => Optic.upper * ν) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero,id_eq] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0))).const_mul Optic.upper
    apply squeeze_zero' _ _ ht
    · exact hw.mono fun ν hν => (mul_nonneg hc.le hν.1.le).trans
        ((le_div_iff₀ hν.1).mp (h ν hν.1 hν.2.le).1)
    exact hw.mono fun ν hν => (div_le_iff₀ hν.1).mp (h ν hν.1 hν.2.le).2
  exact ⟨he,he.limUnder_eq,c,Optic.upper,hc,h,
    le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hu) hl,
    liminf_le_limsup ⟨Optic.upper,hu⟩ ⟨c,hl⟩,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hl) hu⟩

end Cycles
