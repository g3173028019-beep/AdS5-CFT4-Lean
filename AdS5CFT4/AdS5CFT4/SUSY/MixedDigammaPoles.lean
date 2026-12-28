import AdS5CFT4.SUSY.OneLoopMellinTriple
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! # Genuine simple poles of the string-loop Mellin digamma
Show the rescaled digamma tends to +1 at every crossed argument −n−h.
The finite recurrence is used on a punctured disk, not at the totalized
values of Gamma or its derivative at the nonpositive integers. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedString
open OneLoopLC Hahn

theorem regular_disk {h:ℂ}(small:‖h‖<1)(nz:h≠0)(n m:ℕ): -(n:ℂ)-h≠-m:=by
  intro E
  have H:h=(((m:ℝ)-(n:ℝ):ℝ):ℂ):=by push_cast;linear_combination -E
  rw [H,Complex.norm_real,Real.norm_eq_abs,abs_lt] at small
  rcases lt_trichotomy m n with A|A|A
  · have K:(m:ℝ)+1≤n:=by exact_mod_cast A
    linarith [small.1]
  · subst m;simp at H;exact nz H
  · have K:(n:ℝ)+1≤m:=by exact_mod_cast A
    linarith [small.2]

theorem psi_one:ContinuousAt Complex.digamma 1:=by
  have A:AnalyticAt ℂ Complex.Gamma 1:=by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have R:∀ᶠ z:ℂ in 𝓝 1,0<z.re:=Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num:0<(1:ℂ).re))
    exact R.mono (fun _ a↦gamma_diff a)
  change ContinuousAt (fun z:ℂ↦deriv Complex.Gamma z/Complex.Gamma z) 1
  exact A.deriv.continuousAt.div A.continuousAt (by simp)

theorem psi_pole (n:ℕ):Tendsto (fun h:ℂ↦h*Complex.digamma (-(n:ℂ)-h)) hole (𝓝 1):=by
  have I:Tendsto (fun h:ℂ↦h) hole (𝓝 0):=nhdsWithin_le_nhds
  have S:∀ᶠ h:ℂ in hole,‖h‖<1:=by simpa using I.norm.eventually (gt_mem_nhds (by norm_num:‖(0:ℂ)‖<1))
  induction n with
  | zero=>
    have G:Tendsto (fun h:ℂ↦1-h) hole (𝓝 1):=by simpa using I.const_sub (1:ℂ)
    have T:=(I.mul (psi_one.tendsto.comp G)).add_const 1
    simp only [zero_mul,zero_add] at T
    apply T.congr'
    filter_upwards [S,self_mem_nhdsWithin (s:={0}ᶜ)] with h N Z
    change h≠0 at Z;have R:=Complex.digamma_apply_add_one (-(0:ℂ)-h) (regular_disk N Z 0)
    norm_num at R ⊢;rw [show -h+1=1-h by ring] at R
    rw [R];field_simp [Z] <;>ring
  | succ n ih=>
    let w:=fun h:ℂ↦ -((n+1:ℕ):ℂ)-h
    have D:Tendsto w hole (𝓝 (-((n+1:ℕ):ℂ))):=by simpa [w] using I.const_sub (-((n+1:ℕ):ℂ))
    have Ne: -((n+1:ℕ):ℂ)≠0:=by exact neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    have T:=ih.sub (I.mul (D.inv₀ Ne));rw [zero_mul,sub_zero] at T
    apply T.congr'
    filter_upwards [S,self_mem_nhdsWithin (s:={0}ᶜ)] with h N Z
    change h≠0 at Z;have R:=Complex.digamma_apply_add_one (w h) (regular_disk N Z (n+1))
    rw [show w h+1= -(n:ℂ)-h by unfold w;push_cast;ring] at R
    change h*Complex.digamma (-(n:ℂ)-h)-h*(w h)⁻¹=h*Complex.digamma (w h)
    rw [R];ring

#print axioms psi_pole
end AdS5CFT4.SUSY.MixedString
