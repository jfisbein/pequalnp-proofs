import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_137

noncomputable def f (x : ℝ) : ℝ := 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6

theorem f_cont : Continuous f := by
  unfold f; fun_prop

theorem root (a b : ℝ) (hab : a ≤ b) (h : (f a < 0 ∧ 0 < f b) ∨ (f b < 0 ∧ 0 < f a)) :
    ∃ r, a < r ∧ r < b ∧ f r = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Ioo hab f_cont.continuousOn ⟨h1, h2⟩
    exact ⟨r, hr1, hr2, hr⟩
  · obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Ioo' hab f_cont.continuousOn ⟨h1, h2⟩
    exact ⟨r, hr1, hr2, hr⟩

theorem main : ∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧
    200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0 := by
  obtain ⟨r1, h1a, h1b, h1⟩ := root 0 (1/2) (by norm_num) (Or.inr ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r2, h2a, h2b, h2⟩ := root (1/2) (7/10) (by norm_num) (Or.inl ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r3, h3a, h3b, h3⟩ := root (7/10) (9/10) (by norm_num) (Or.inr ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r4, h4a, h4b, h4⟩ := root (9/10) 1 (by norm_num) (Or.inl ⟨by norm_num [f], by norm_num [f]⟩)
  refine ⟨{r1, r2, r3, r4}, ?_, ?_⟩
  · have h4 : ({r1, r2, r3, r4} : Finset ℝ).card = 4 :=
      Finset.card_eq_four.mpr ⟨r1, r2, r3, r4, ne_of_lt (by linarith), ne_of_lt (by linarith),
        ne_of_lt (by linarith), ne_of_lt (by linarith), ne_of_lt (by linarith), ne_of_lt (by linarith), rfl⟩
    omega
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨h1a, by linarith, h1⟩
    · exact ⟨by linarith, by linarith, h2⟩
    · exact ⟨by linarith, by linarith, h3⟩
    · exact ⟨by linarith, h4b, h4⟩

end PEqualNP.Outside.L_gct_137

theorem PEqualNP.Outside.L_gct_137 : (∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0) :=
  PEqualNP.Outside.L_gct_137.main
