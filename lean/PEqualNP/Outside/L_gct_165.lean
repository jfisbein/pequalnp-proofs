import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_165_aux

open MvPolynomial

noncomputable def lin (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ) (i : Fin 3) (j : Fin q) :
    MvPolynomial (Option (Fin d)) ℂ :=
  X none + ∑ k, C (l k (i, j)) * X (some k)

theorem main (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ)
    (h : ∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3)
    (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S) :
    ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3 := by
  have hFG : (∑ j, lin d q l 0 j * lin d q l 1 j * lin d q l 2 j) =
      C (q : ℂ) * X none ^ 3 := by
    apply MvPolynomial.funext
    intro x
    have hx := h (x none) (fun k => x (some k))
    simp only [lin, map_sum, map_mul, map_add, map_pow, eval_X, eval_C] at hx ⊢
    rw [← hx]
    simp only [mul_comm]
  have := congrArg (aeval (fun o : Option (Fin d) => o.elim ε u)) hFG
  simp only [lin, map_sum, map_mul, map_add, map_pow, aeval_X, aeval_C, Option.elim,
    map_natCast] at this
  exact this

end PEqualNP.Outside.L_gct_165_aux

theorem PEqualNP.Outside.L_gct_165 : (∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3) := by
  intro d q l h S _ _ ε u
  exact PEqualNP.Outside.L_gct_165_aux.main d q l h S ε u
