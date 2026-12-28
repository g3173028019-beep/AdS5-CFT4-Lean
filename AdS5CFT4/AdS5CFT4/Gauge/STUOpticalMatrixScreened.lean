import AdS5CFT4.Gauge.STUOpticalMatrixRadial
import AdS5CFT4.Gauge.STUOpticalMatrixCalculus
/-! The literal screened compact radial fields and their
measured flux. The original STU equations will be recovered
by the actual static frame and its first/second derivatives. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Complex Matrix Set
open ShearVolterra (Seg)
open BulkSound (extn ext_val)
open scoped Topology
def Wv(P:Params)(s:ℂ)(a:CV)(u:ℝ):CVector:=fun i=>Y P s a u i
def Wd(P:Params)(s:ℂ)(a:CV)(u:ℝ):CVector:=fun i=>extn (Volterra.slope (input P) s a i) u
def Jv(P:Params)(s:ℂ)(a:CV)(u:ℝ):CVector:=fun i=> -s*Z P s a u i
def alphaEff(P:Params)(u:ℝ):CMat:=((u:ℂ)⁻¹)•cmat (Abar P u)
def KEff(P:Params)(u:ℝ):CMat:=((black P.Q P.h u:ℂ)/(u:ℂ))•cmat (Abar P u)
theorem Wvjet(P:Params)(s:ℂ)(a:CV)(u:ℝ)(i:I):
    HasDerivAt (fun t=>Wv P s a t i) (Wd P s a u i) u:=Yjet P s a u i
theorem weighted_Wd(P:Params)(s:ℂ)(a:CV)(u:Seg)(i:I):
    (cmat (Abar P u)*ᵥWd P s a u) i=wt P s a i u:=by
  unfold Wd wt cmat Matrix.mulVec dotProduct
  rw [Volterra.act_apply]
  simp [ext_val,Amap]
theorem actual_Jv(P:Params){s:ℂ}(hs:Volterra.good (input P) s)(a:CV){u:ℝ}(hu:u∈Set.Ioo 0 1):
    KEff P u*ᵥWd P s a u-s•(alphaEff P u*ᵥWv P s a u)=Jv P s a u:=by
  let t:Seg:=⟨u,hu.1.le,hu.2.le⟩
  ext i
  have E:=actual_radial P hs a t hu.1 i
  rw [←weighted_Wd P s a t i] at E
  change _ = s*((cmat (Abar P u)*ᵥWv P s a u) i-(u:ℂ)*Z P s a u i) at E
  unfold KEff alphaEff Jv
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [ofReal_ne_zero.mpr hu.1.ne']
  linear_combination E
theorem Jvjet(P:Params)(s:ℂ)(a:CV){u:ℝ}(hu:u∈Set.Ioo 0 1)(i:I):
    HasDerivAt (fun t=>Jv P s a t i) ((s•(alphaEff P u*ᵥWd P s a u)) i) u:=by
  apply ((Zjet P s a ⟨hu.1,hu.2.le⟩ i).const_mul (-s)).congr_deriv
  unfold alphaEff
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul]
  let t:Seg:=⟨u,hu.1.le,hu.2.le⟩
  rw [show (cmat (Abar P u)*ᵥWd P s a u) i=wt P s a i t from weighted_Wd P s a t i,show extn (wt P s a i) u=wt P s a i t from ext_val _ t]
  ring
#print axioms actual_Jv
#print axioms Jvjet
end AdS5CFT4.Gauge.STUOptical
