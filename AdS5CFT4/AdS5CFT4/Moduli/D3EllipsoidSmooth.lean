import AdS5CFT4.Moduli.D3EllipsoidRadiusJet
import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! Twice Fréchet differentiable confocal radius in the regular
Cartesian exterior. Upgrade the explicit IVT root and partial
derivative to genuine local smoothness using the ordinary implicit
function theorem and its independently computed nonzero derivative. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset
open scoped BigOperators Topology ContDiff
abbrev C6:=Fin 6→ℝ
def confocalC (a:R6)(w:C6×ℝ):ℝ:=confocal a w.2 (WithLp.toLp 2 w.1)
def radiusC (a:R6)(y:C6):ℝ:=radiusSq a (WithLp.toLp 2 y)
theorem confocalC_smooth {a:R6}(an:∀i,0≤a i){s:ℝ}(sp:0<s)(y:C6):
    ContDiffAt ℝ 2 (confocalC a) (y,s):=by
  change ContDiffAt ℝ 2 (fun w:C6×ℝ=>∑i:Fin 6,w.1 i^2/(w.2+a i)) (y,s)
  apply ContDiffAt.sum
  intro i _
  have c:ContDiffAt ℝ 2 (fun w:C6×ℝ=>w.1 i^2) (y,s):=by fun_prop
  have d:ContDiffAt ℝ 2 (fun w:C6×ℝ=>w.2+a i) (y,s):=by fun_prop
  exact c.div d (p_pos an sp i).ne'
theorem confocalC_radial_jet {a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y)):
    HasDerivAt (fun s=>confocalC a (y,s))
      (-radD a (WithLp.toLp 2 y)) (radiusC a y):=by
  have sp:0<radiusC a y:=(radius_spec hy).1
  change HasDerivAt (fun s=>∑i:Fin 6,y i^2/(s+a i)) _ _
  have H:HasDerivAt (fun s=>∑i:Fin 6,y i^2/(s+a i))
      (∑i:Fin 6,-(y i)^2/(radiusC a y+a i)^2) (radiusC a y):=by
    apply HasDerivAt.fun_sum;intro i _
    apply ((hasDerivAt_const (radiusC a y) ((y i)^2)).div
      ((hasDerivAt_id (radiusC a y)).add_const (a i)) (p_pos an sp i).ne').congr_deriv
    simp [id_eq] <;>ring
  apply H.congr_deriv
  rw [radD_sq]
  unfold z
  simp only [div_pow,←neg_div,←sum_neg_distrib]
  rfl
theorem radiusC_smooth {a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y)):
    ContDiffAt ℝ 2 (radiusC a) y:=by
  let s:=radiusC a y
  let D:=radD a (WithLp.toLp 2 y)
  have sp:0<s:=(radius_spec hy).1
  have Dp:0<D:=radD_pos an hy
  have h:ContDiffAt ℝ 2 (confocalC a) (y,s):=confocalC_smooth an sp y
  have f:=h.differentiableAt (by norm_num : (2:ℕ∞ω)≠0)
  let M:=fderiv ℝ (confocalC a) (y,s) ∘L ContinuousLinearMap.inr ℝ C6 ℝ
  have J:HasDerivAt (fun t:ℝ=>(y,s+t)) ((0:C6),(1:ℝ)) 0:=by
    have d:HasDerivAt (fun t:ℝ=>s+t) 1 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_add s
    exact (hasDerivAt_const (0:ℝ) y).prodMk d
  have hh:HasDerivAt (fun t=>confocalC a (y,s+t)) (-D) 0:=by
    have l:HasDerivAt (fun t:ℝ=>s+t) 1 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_add s
    have k:= (confocalC_radial_jet an hy).comp_of_eq 0 l (by simp [s])
    change HasDerivAt (fun t:ℝ=>confocalC a (y,s+t)) _ 0 at k
    simpa [s,D] using k
  have m1:M 1=(-D):=by
    have hf:=f.hasFDerivAt.comp_hasDerivAt_of_eq 0 J (by simp)
    exact hf.unique hh
  let e:ℝ ≃L[ℝ] ℝ:=ContinuousLinearEquiv.smulLeft (Units.mk0 (-D) (neg_ne_zero.mpr Dp.ne'))
  have EM:M=e.toContinuousLinearMap:=by
    apply ContinuousLinearMap.ext;intro x
    calc M x=M (x • (1:ℝ)):=by simp
      _=x • M 1:=M.map_smul _ _
      _=e x:=by rw [m1];simp [e,smul_eq_mul];ring
  have inv:M.IsInvertible:=⟨e,EM.symm⟩
  have pn:(2:ℕ∞ω)≠0:=by norm_num
  let ψ:=h.implicitFunction pn inv
  have ψh:ContDiffAt ℝ 2 ψ y:=h.contDiffAt_implicitFunction pn inv
  have ψs:ψ y=s:=h.implicitFunction_apply_self pn inv
  have enear:∀ᶠ z in 𝓝 y,confocalC a (z,ψ z)=confocalC a (y,s):=
    h.eventually_apply_implicitFunction pn inv
  have pos:∀ᶠ z in 𝓝 y,0<ψ z:=ψh.continuousAt.tendsto.eventually
      (eventually_gt_nhds (show 0<ψ y by rw [ψs];exact sp))
  apply ψh.congr_of_eventuallyEq
  filter_upwards [enear,pos] with z hz zp
  have E:confocal a (ψ z) (WithLp.toLp 2 z)=1:=hz.trans (radius_spec hy).2
  exact radius_unique an zp E
#print axioms confocalC_smooth
#print axioms radiusC_smooth
end AdS5CFT4.Moduli.Ellipsoid
