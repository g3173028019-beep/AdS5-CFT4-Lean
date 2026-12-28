import AdS5CFT4.Moduli.D3FiveTensor
import AdS5CFT4.Moduli.D3MulticenterJet

/-! Full, generically non-spherical, source-free-region D3 Einstein
equation. The covariant source is the RR exterior contraction transformed
from the orthonormal frame by the *actual* metric vielbein. A Hodge dual
and the conventional canonical normalization are explicit. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Real Set
open scoped BigOperators
open IIB.RR.Multi
def frameComponent (A:ℝ) (d:Warp.Der) (a:Fin 6):ℝ := 4*exp (-A)*d a
def toTen : Warp.Ix→IIB.RR.IX | .p i=>pi4 i | .t a=>ti a
def eScale (A:ℝ):Warp.Ix→ℝ | .p _=>exp (-A) | .t _=>exp A
def curvedStress (A:ℝ) (d:Warp.Der) (i j:Warp.Ix) :=
  eScale A i*eScale A j*stress (frameComponent A d) (toTen i) (toTen j)

theorem frameNorm (A:ℝ) (d:Warp.Der) :
    ∑a,frameComponent A d a*frameComponent A d a=16*exp (-A)^2*Warp.norm2 d := by
  simp only [frameComponent,Warp.norm2,Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring

theorem mapped_stress (A:ℝ) (d:Warp.Der) (i j:Warp.Ix) :
    curvedStress A d i j=Warp.tensor (exp (-4*A)) d (-4*Warp.norm2 d) i j := by
  have ep:exp (-4*A)=exp (-A)^4 := by rw [←Real.exp_nat_mul]; congr 1; ring
  have neg:exp (-A)=(exp A)⁻¹:=exp_neg _
  unfold curvedStress
  cases i with
  | p i =>
    cases j with
    | p j =>
      rw [show toTen (.p i)=pi4 i from rfl,show toTen (.p j)=pi4 j from rfl,stress_parallel,frameNorm]
      have et:(IIB.RR.eta (pi4 i):ℝ)=Warp.η i := by
        fin_cases i <;> norm_num [IIB.RR.eta,Warp.η,pi4,Fin.ext_iff]
      rw [ep]; simp only [Warp.tensor,eScale,et,Warp.ηm]; split_ifs <;> ring
    | t j => simp [Warp.tensor,toTen,eScale,(stress_mixed _ i j).1]
  | t i =>
    cases j with
    | p j => simp [Warp.tensor,toTen,eScale,(stress_mixed _ j i).2]
    | t j =>
      rw [show toTen (.t i)=ti i from rfl,show toTen (.t j)=ti j from rfl,stress_trans,frameNorm]
      simp [frameComponent,Warp.tensor,Warp.kd,eScale,neg]; split_ifs <;> field_simp <;> ring

/-- Electric field from the actual D3 potential −H⁻¹ vol₁,₃: in the
vielbein of H^{∓1/2} metric, d(−H⁻¹) has canonical F_(0123a)
component H^{-5/4} H_a, equal to 4 exp(−A) A_a. -/
theorem electric_origin {K:ℕ} (h:ℝ) (P:Fin K→D3Transverse) (Q:Fin K→ℝ)
    (y:D3Transverse) (reg:∀a,y≠P a) (pos:0<multiWarp h P Q y) (a:Fin 6) :
    exp (3*warpA h P Q y)*cartesianPartial (fun r↦ -(multiWarp h P Q r)⁻¹) a y=
      frameComponent (warpA h P Q y) (warpD h P Q y) a := by
  have dh:=d_warp h P Q y reg a
  have iv:= (dh.inv (by simpa using pos.ne')).neg.deriv
  have trans:exp (3*warpA h P Q y)=exp (4*warpA h P Q y)*exp (-warpA h P Q y) := by
    rw [←exp_add]; congr 1; ring
  have four:exp (4*warpA h P Q y)=multiWarp h P Q y := by
    unfold warpA; rw [show 4*(log (multiWarp h P Q y)/4)=log (multiWarp h P Q y) by ring,exp_log pos]
  change deriv (fun t:ℝ↦-(multiWarp h P Q (y+t • transverseAxis a))⁻¹) 0=_ at iv
  rw [cartesianPartial,iv,trans,four]; simp [frameComponent,warpD]; field_simp <;> ring

theorem sourced_multicenter_Einstein {K:ℕ} (h:ℝ) (P:Fin K→D3Transverse) (Q:Fin K→ℝ)
    (hk:0<K) (h0:0≤h) (hQ:∀a,0<Q a) (y:D3Transverse) (reg:y∉range P) (i j:Warp.Ix) :
    Warp.cartRicci (warpA h P Q) y i j=curvedStress (warpA h P Q y) (warpD h P Q y) i j := by
  rw [mapped_stress,full_Ricci h P Q hk h0 hQ y reg]

#print axioms sourced_multicenter_Einstein
#print axioms electric_origin
end AdS5CFT4.Moduli.Multi
