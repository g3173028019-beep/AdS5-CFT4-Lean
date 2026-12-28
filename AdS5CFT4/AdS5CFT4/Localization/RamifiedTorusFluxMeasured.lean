import AdS5CFT4.Localization.RamifiedTorusFluxMajor
import Mathlib.Analysis.Calculus.SmoothSeries
/-! Original compact flux sum differentiated with respect to the two
surface parameters. All normal/tangent readouts are true weighted
summable flux moments, not inferred from the modular law. -/
noncomputable section
open Real Complex Filter Set
namespace AdS5CFT4.Localization.RamifiedTorus
def alphaTotal (d x y a e : ℝ) : ℂ := ∑'p : Pair,alphaJet d x y a e p
def etaTotal (d x y a e : ℝ) : ℂ := ∑'p : Pair,etaJet d x y a e p
def normalTerm (d x y a e : ℝ) (p : Pair) : ℂ :=
  weight d x y a e p.1 p.2*((d*((p.1:ℝ)-a):ℝ):ℂ)
def tangentTerm (d x y a e : ℝ) (p : Pair) : ℂ :=
  weight d x y a e p.1 p.2*(p.2:ℂ)
def normalTotal (d x y a e : ℝ) : ℂ := ∑'p : Pair,normalTerm d x y a e p
def tangentTotal (d x y a e : ℝ) : ℂ := ∑'p : Pair,tangentTerm d x y a e p
def normalMean (d x y a e : ℝ) : ℂ := normalTotal d x y a e/theta d x y a e
def tangentMean (d x y a e : ℝ) : ℂ := tangentTotal d x y a e/theta d x y a e
theorem alpha_hasDeriv {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    HasDerivAt (fun s:ℝ ↦ theta d x y s e) (alphaTotal d x y a e) a := by
  let R:=|a|+1
  have I : a∈Ioo (a-1) (a+1) := ⟨by linarith,by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected
    (g:=fun (p:Pair) (s:ℝ) ↦weight d x y s e p.1 p.2)
    (g':=fun (p:Pair) (s:ℝ) ↦alphaJet d x y s e p)
    (t:=Ioo (a-1) (a+1)) (y₀:=a)
    (local_major_summable hd hy x R) isOpen_Ioo (convex_Ioo ..).isPreconnected
    (fun p s _ ↦alpha_deriv_term d x y s e p)
    (fun p s hs ↦by
      have H : |s|≤R := abs_le.mpr ⟨by dsimp [R];linarith [hs.1,neg_abs_le a],by dsimp [R];linarith [hs.2,le_abs_self a]⟩
      exact major_for_insert hd hy H x e p _ (common_coeff_bounds hd hy H x p).1)
    I (weight_summable hd hy x a e) I
theorem eta_hasDeriv {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    HasDerivAt (fun s:ℝ ↦ theta d x y a s) (etaTotal d x y a e) e := by
  exact hasDerivAt_tsum
    (g:=fun (p:Pair) (s:ℝ) ↦weight d x y a s p.1 p.2)
    (g':=fun (p:Pair) (s:ℝ) ↦etaJet d x y a s p)
    (local_major_summable hd hy x |a|)
    (fun p s ↦eta_deriv_term d x y a s p)
    (fun p s ↦major_for_insert hd hy (le_refl |a|) x s p _ (common_coeff_bounds hd hy (le_refl |a|) x p).2.1)
    (weight_summable hd hy x a 0) e
theorem normal_summable {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    Summable (normalTerm d x y a e) :=
  Summable.of_norm_bounded (local_major_summable hd hy x |a|)
    (fun p ↦major_for_insert hd hy (le_refl |a|) x e p _ (common_coeff_bounds hd hy (le_refl |a|) x p).2.2.1)
theorem tangent_summable {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    Summable (tangentTerm d x y a e) :=
  Summable.of_norm_bounded (local_major_summable hd hy x |a|)
    (fun p ↦major_for_insert hd hy (le_refl |a|) x e p _ (common_coeff_bounds hd hy (le_refl |a|) x p).2.2.2)
theorem alpha_readout {d y : ℝ} (hd : 0<d) (hy : 0<y) (x a e : ℝ) :
    alphaTotal d x y a e=2*π*(y:ℂ)*normalTotal d x y a e-2*π*Complex.I*(x:ℂ)*tangentTotal d x y a e := by
  have E (p:Pair):alphaJet d x y a e p=
      2*π*(y:ℂ)*normalTerm d x y a e p-2*π*Complex.I*(x:ℂ)*tangentTerm d x y a e p := by
    unfold alphaJet alphaCoeff normalTerm tangentTerm
    push_cast;ring
  unfold alphaTotal normalTotal tangentTotal
  simp_rw [E]
  rw [Summable.tsum_sub ((normal_summable hd hy x a e).mul_left _)
    ((tangent_summable hd hy x a e).mul_left _),tsum_mul_left,tsum_mul_left]
theorem eta_readout (d x y a e : ℝ) :
    etaTotal d x y a e= -2*π*Complex.I*tangentTotal d x y a e := by
  have E (p:Pair):etaJet d x y a e p= -2*π*Complex.I*tangentTerm d x y a e p := by
    unfold etaJet etaCoeff tangentTerm;ring
  unfold etaTotal tangentTotal
  simp_rw [E]
  rw [tsum_mul_left]
#print axioms alpha_hasDeriv
#print axioms eta_hasDeriv
#print axioms alpha_readout
#print axioms eta_readout
end AdS5CFT4.Localization.RamifiedTorus
