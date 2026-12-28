import AdS5CFT4.SUSY.RadialTubeDerivative
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
/-! Genuine joint complex Fréchet derivative of the measured angular/time
series. A single open product ball has a shared spectral damping margin,
so the operator norms of all complex-linear derivatives are summable.
This establishes joint holomorphy rather than merely analytic slices. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Complex Filter Set PositiveCrossing RadialSpectralInverse Metric ContinuousLinearMap
open scoped Topology Classical

def jointCellDerivative{ι:Type*}(d:ι→AngularDatum)(m n:ℕ)(z:ℂ × ℂ)(p:AngularCell ι):ℂ × ℂ →L[ℂ] ℂ:=
  tubeCell d (m+1) n z.1 z.2 p • ContinuousLinearMap.fst ℂ ℂ ℂ+
  tubeCell d m (n+1) z.1 z.2 p • ContinuousLinearMap.snd ℂ ℂ ℂ

lemma actual_joint_cell_derivative{ι:Type*}(d:ι→AngularDatum)(m n:ℕ)(z:ℂ × ℂ)(p:AngularCell ι):
    HasFDerivAt (fun x:ℂ × ℂ=>tubeCell d m n x.1 x.2 p) (jointCellDerivative d m n z p) z:=by
  let a:ℂ:=(tubeReference d p:ℂ)*(-(tubeEnergy d p:ℂ))^m
  let ap:ℂ:=(tubeReference d p:ℂ)*(-(tubeEnergy d p:ℂ))^(m+1)
  let b:ℂ:= -(tubeEnergy d p:ℂ)
  have A:HasDerivAt (fun t:ℂ=>a*Complex.exp (b*t)) (ap*Complex.exp (b*z.1)) z.1:=by
    have E:=(((hasDerivAt_id z.1).const_mul b).cexp.const_mul a)
    convert E using 1
    dsimp [a,ap,b]
    simp only [id_eq,mul_one,pow_succ]
    ring
  have B:=actual_angular_jet_deriv p.2 n z.2
  have D₁:=A.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜:=ℂ) (p:=z))
  have D₂:=B.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜:=ℂ) (p:=z))
  have U:=D₁.mul D₂
  change HasFDerivAt (fun x:ℂ × ℂ=>tubeCell d m n x.1 x.2 p)
    ((a*Complex.exp (b*z.1)) • (toSpanSingleton ℂ (angularJet p.2 (n+1) z.2) ∘SL snd ℂ ℂ ℂ)+
      angularJet p.2 n z.2 • (toSpanSingleton ℂ (ap*Complex.exp (b*z.1)) ∘SL fst ℂ ℂ ℂ)) z at U
  have L:((a*Complex.exp (b*z.1)) • (toSpanSingleton ℂ (angularJet p.2 (n+1) z.2) ∘SL snd ℂ ℂ ℂ)+
      angularJet p.2 n z.2 • (toSpanSingleton ℂ (ap*Complex.exp (b*z.1)) ∘SL fst ℂ ℂ ℂ))=
      jointCellDerivative d m n z p:=by
    apply ContinuousLinearMap.ext
    intro v
    simp [jointCellDerivative,tubeCell,a,ap,b,ContinuousLinearMap.comp_apply]
    ring
  rw [L] at U
  exact U

lemma joint_cell_norm{ι:Type*}(d:ι→AngularDatum)(m n:ℕ)(z:ℂ × ℂ)(p:AngularCell ι):
    ‖jointCellDerivative d m n z p‖≤‖tubeCell d (m+1) n z.1 z.2 p‖+‖tubeCell d m (n+1) z.1 z.2 p‖:=by
  unfold jointCellDerivative
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))

lemma joint_ball_margin(z x:ℂ × ℂ)(a:ℝ)(A:3*a=z.1.re-|z.2.im|)(Z:x∈ball z a):
    a≤x.1.re-|x.2.im|:=by
  have M:‖x-z‖<a:=by simpa [mem_ball,dist_eq_norm] using Z
  have E:‖x.1-z.1‖≤‖x-z‖:=norm_fst_le (x-z)
  have F:‖x.2-z.2‖≤‖x-z‖:=norm_snd_le (x-z)
  have U:|x.1.re-z.1.re|≤‖x.1-z.1‖:=by simpa [Complex.sub_re] using Complex.abs_re_le_norm (x.1-z.1)
  have V:|x.2.im-z.2.im|≤‖x.2-z.2‖:=by simpa [Complex.sub_im] using Complex.abs_im_le_norm (x.2-z.2)
  have W:|x.2.im|≤|x.2.im-z.2.im|+|z.2.im|:=by simpa only [sub_add_cancel] using abs_add_le (x.2.im-z.2.im) z.2.im
  linarith [neg_le_abs (x.1.re-z.1.re)]

theorem actual_tube_joint_derivative{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)
    (R:Summable (tubeReference d))(m n:ℕ)(z:ℂ × ℂ)(H:|z.2.im|<z.1.re):
    HasFDerivAt (fun x:ℂ × ℂ=>tubeJet d m n x.1 x.2) (∑'p,jointCellDerivative d m n z p) z:=by
  let a:ℝ:=(z.1.re-|z.2.im|)/3
  have A:0<a:=by dsimp [a];linarith
  have A3:3*a=z.1.re-|z.2.im|:=by dsimp [a];ring
  have M:z∈ball z a:=mem_ball_self A
  apply hasFDerivAt_tsum_of_isPreconnected (s:=ball z a) (x₀:=z)
    (R.mul_right (momentBound ((m+1)+n) a+momentBound (m+(n+1)) a))
    isOpen_ball (convex_ball z a).isPreconnected (fun p x _=>actual_joint_cell_derivative d m n x p) _ M
    (actual_tube_jet_summable d D R m n z.1 z.2 H).of_norm M
  intro p x hx
  have G:=joint_ball_margin z x a A3 hx
  apply (joint_cell_norm d m n x p).trans
  rw [mul_add]
  exact add_le_add (actual_tube_jet_major d D (m+1) n x.1 x.2 a A G p)
    (actual_tube_jet_major d D m (n+1) x.1 x.2 a A G p)

#print axioms actual_joint_cell_derivative
#print axioms actual_tube_joint_derivative
end AdS5CFT4.SUSY.RadialAngular
