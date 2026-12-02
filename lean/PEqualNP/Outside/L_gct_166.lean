import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) := by
  intro d q g hq hc hs
  classical
  set S : Set (MvPolynomial (Fin d) ℂ) := Set.range fun j => g j - 1 with hS
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℂ S
  have hbfin : b.Finite := (Set.finite_range _).subset hbS
  have : Fintype b := hbfin.fintype

  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : MvPolynomial (Fin d) ℂ) ∈ Submodule.span ℂ (Set.range g) := by
    have hsum : ∑ j, g j ∈ Submodule.span ℂ (Set.range g) :=
      Submodule.sum_mem _ (fun j _ => Submodule.subset_span ⟨j, rfl⟩)
    have e : (1 : MvPolynomial (Fin d) ℂ) = (q : ℂ)⁻¹ • ∑ j, g j := by
      rw [hs, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ hq0, MvPolynomial.C_1]
    rw [e]
    exact Submodule.smul_mem _ _ hsum

  have hzero : ∀ x ∈ Submodule.span ℂ S, MvPolynomial.constantCoeff x = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => MvPolynomial.constantCoeff x = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      simp [hc j]
    · simp
    · intro y z _ _ hy hz
      simp [hy, hz]
    · intro c y _ hy
      rw [MvPolynomial.smul_eq_C_mul, map_mul, hy, mul_zero]
  have h1not : (1 : MvPolynomial (Fin d) ℂ) ∉ Submodule.span ℂ S := by
    intro h
    have := hzero 1 h
    simp at this
  have hle : Submodule.span ℂ S ≤ Submodule.span ℂ (Set.range g) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) h1
  have hlt : Submodule.span ℂ S < Submodule.span ℂ (Set.range g) :=
    lt_of_le_of_ne hle (fun h => h1not (h ▸ h1))
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  have hfr := Submodule.finrank_lt_finrank_of_lt hlt
  refine ⟨b.toFinset, ?_, ?_⟩
  · simp only [Set.coe_toFinset]
    apply le_antisymm
    · exact Ideal.span_mono hbS
    · rw [Ideal.span_le]
      intro x hx
      have hx' : x ∈ Submodule.span ℂ b := by
        rw [hspan]
        exact Submodule.subset_span hx
      refine Submodule.span_induction (p := fun x _ => x ∈ Ideal.span b) ?_ ?_ ?_ ?_ hx'
      · intro y hy
        exact Ideal.subset_span hy
      · exact Ideal.zero_mem _
      · intro y z _ _ hy hz
        exact Ideal.add_mem _ hy hz
      · intro c y _ hy
        rw [MvPolynomial.smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hy
  · have hcard : b.toFinset.card = Module.finrank ℂ (Submodule.span ℂ b) :=
      (finrank_span_set_eq_card hli).symm
    rw [hcard, hspan]
    omega
