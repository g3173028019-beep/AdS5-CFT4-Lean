import AdS5CFT4.Moduli.D3Throat
import AdS5CFT4.Moduli.MultiCenterString
/-! Literal Lorentzian fundamental-string pullback on a stretched
transverse segment, allowing a longitudinal-in-brane profile X(t,r)
with its actual time/radial jets v,q in one parallel spatial direction.
The background H can be a genuine positive multicenter warp. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingF1
open Matrix MeasureTheory Set Real
open scoped Matrix Interval BigOperators

def tTan(v:ℝ):FourTangent:=![1,v,0,0]
def rTan(q:ℝ):FourTangent:=![0,q,0,0]
def tan(v q:ℝ)(i:Fin 2):FourTangent:=if i=0 then tTan v else rTan q
def transTan(u:D3Transverse)(i:Fin 2):D3Transverse:=if i=0 then 0 else u

def actualGram(H v q:ℝ)(u:D3Transverse):Matrix (Fin 2) (Fin 2) ℝ:=
  fun i j=>d3MetricPair H (tan v q i) (tan v q j) (transTan u i) (transTan u j)

theorem gram_components(H v q:ℝ)(u:D3Transverse):
    actualGram H v q u =
    !![(sqrt H)⁻¹*(-1+v^2),(sqrt H)⁻¹*(v*q);
       (sqrt H)⁻¹*(v*q),sqrt H*‖u‖^2+(sqrt H)⁻¹*q^2]:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [actualGram,d3MetricPair,tan,transTan,tTan,rTan,minkowski4,
      Fin.sum_univ_four,real_inner_self_eq_norm_sq] <;>ring <;>simp

theorem actual_determinant {H:ℝ}(Hp:0<H)(v q:ℝ)(u:D3Transverse):
    -(actualGram H v q u).det=(1-v^2)*‖u‖^2+q^2/H:=by
  rw [gram_components,Matrix.det_fin_two_of]
  have S:0<sqrt H:=sqrt_pos.mpr Hp
  rw [show q^2/H=q^2/(sqrt H)^2 by rw [sq_sqrt Hp.le] ]
  field_simp [S.ne'] <;>ring

def dynamicSpeed(H v q:ℝ)(u:D3Transverse):ℝ:=sqrt (-(actualGram H v q u).det)

theorem rigid_speed {H v:ℝ}(Hp:0<H)(vp:v^2≤1)(u:D3Transverse):
    dynamicSpeed H v 0 u=sqrt (1-v^2)*‖u‖:=by
  rw [dynamicSpeed,actual_determinant Hp,zero_pow (by norm_num:2≠0),zero_div,add_zero,
    sqrt_mul (sub_nonneg.mpr vp),sqrt_sq (norm_nonneg _)]

/-- These are true tangent jets of the affine rigid embedding
x^1(t)=vt and y(s)=(1−s)a+sb in the original coordinates. -/
theorem rigid_embedding_jets(v t s:ℝ)(a b:D3Transverse):
    HasDerivAt (fun t:ℝ=>v*t) v t ∧
    HasDerivAt (AffineMap.lineMap a b) (b-a) s:=
  ⟨by simpa using (hasDerivAt_id t).const_mul v,straight_has_velocity a b s⟩

def movingLag(α:ℝ)(H:ℝ→ℝ)(v:ℝ)(a b:D3Transverse):ℝ:=
  -stringTension α*∫ s in (0:ℝ)..1,dynamicSpeed (H s) v 0 (b-a)

theorem actual_rigid_action(α v:ℝ)(vp:v^2≤1)(H:ℝ→ℝ)(a b:D3Transverse)
    (hH:∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1),0<H s):
    movingLag α H v a b= -(stringTension α*‖b-a‖)*sqrt (1-v^2):=by
  unfold movingLag
  have E:(fun s=>dynamicSpeed (H s) v 0 (b-a))=ᵐ[volume.restrict (Ι (0:ℝ) 1)]
      (fun _=>sqrt (1-v^2)*‖b-a‖):=by
    apply (ae_restrict_of_ae_restrict_of_subset (by simp [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) hH).mono
    intro s hs;exact rigid_speed hs vp _
  rw [intervalIntegral.integral_congr_ae_restrict E]
  simp
  ring

#print axioms gram_components
#print axioms actual_determinant
#print axioms actual_rigid_action
end AdS5CFT4.Moduli.MovingF1
