import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_141

noncomputable def f (x : ℝ) : ℝ := (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13)

theorem f_cont : Continuous f := by
  unfold f; fun_prop

theorem root (a b : ℝ) (hab : a ≤ b) (h : (f a < 0 ∧ 0 < f b) ∨ (f b < 0 ∧ 0 < f a)) :
    ∃ r, a < r ∧ r < b ∧ f r = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Ioo hab f_cont.continuousOn ⟨h1, h2⟩
    exact ⟨r, hr1, hr2, hr⟩
  · obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Ioo' hab f_cont.continuousOn ⟨h1, h2⟩
    exact ⟨r, hr1, hr2, hr⟩

theorem main : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) := by
  obtain ⟨r1, h1a, h1b, h1⟩ := root (3/4) (153/200) (by norm_num) (Or.inr ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r2, h2a, h2b, h2⟩ := root (153/200) (71/80) (by norm_num) (Or.inl ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r3, h3a, h3b, h3⟩ := root (71/80) (47/50) (by norm_num) (Or.inr ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r4, h4a, h4b, h4⟩ := root (47/50) (403/400) (by norm_num) (Or.inl ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r5, h5a, h5b, h5⟩ := root (403/400) (91/80) (by norm_num) (Or.inr ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r6, h6a, h6b, h6⟩ := root (91/80) (231/200) (by norm_num) (Or.inl ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨r7, h7a, h7b, h7⟩ := root (231/200) (29/25) (by norm_num) (Or.inr ⟨by norm_num [f], by norm_num [f]⟩)
  let g : Fin 7 → ℝ := ![r1, r2, r3, r4, r5, r6, r7]
  have hg : StrictMono g := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [g] <;> linarith
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg.injective]
    simp
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact ⟨show 0 < r1 by linarith, h1⟩
    · exact ⟨show 0 < r2 by linarith, h2⟩
    · exact ⟨show 0 < r3 by linarith, h3⟩
    · exact ⟨show 0 < r4 by linarith, h4⟩
    · exact ⟨show 0 < r5 by linarith, h5⟩
    · exact ⟨show 0 < r6 by linarith, h6⟩
    · exact ⟨show 0 < r7 by linarith, h7⟩

end PEqualNP.Outside.L_gct_141

theorem PEqualNP.Outside.L_gct_141 : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) :=
  PEqualNP.Outside.L_gct_141.main
