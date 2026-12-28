import AdS5CFT4.Gauge.CylinderKinkWeyl
/-! Actual gauge-one-form conformal pullback to the regular BPST
connection in flat Cartesian order (imaginary I,J,K, real).
The previous BPSTConnection.eta formula has this same orientation;
its cold old 4/3 RoundThreeFrame dependency is not rebuilt. This
new check binds the literal quaternion one-form to that actual
previously checked Cartesian expression (not a new BPST EOM proof). -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron.Weyl
open Quaternion Matrix Complex Real
open AdS5CFT4.Localization.LensHolonomy (qMat)
open scoped Quaternion Matrix
def imag(q:ℍ[ℝ]):ℍ[ℝ]:=⟨0,q.imI,q.imJ,q.imK⟩
def flatA(ρ:ℝ)(x v:ℍ[ℝ]):M:=
    (-1/(Quaternion.normSq x+ρ^2):ℝ) • qMat (imag (star v*x))
def cylinderA(R t0 t:ℝ)(q v:ℍ[ℝ]):M:=
    (-kink R t0 t:ℝ) • qMat (v*star q)
theorem actual_tangent_part(R t u:ℝ)(q v:ℍ[ℝ])(hq:Quaternion.normSq q=1)
    (hv:(v*star q).re=0):
    imag (star (tangent R t u q v)*position R t q)=radius R t^2 • (v*star q):=by
  unfold tangent position
  rw [star_add,Quaternion.star_smul,Quaternion.star_smul,star_star,star_star,add_mul,
      smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_smul,smul_smul,Quaternion.self_mul_star,hq]
  apply Quaternion.ext
  · simp [imag,Quaternion.re_smul,hv]
    right
    simpa [Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] using hv
  · simp [imag,Quaternion.imI_smul,Quaternion.imI_add]
    ring_nf <;>simp
  · simp [imag,Quaternion.imJ_smul,Quaternion.imJ_add]
    ring_nf <;>simp
  · simp [imag,Quaternion.imK_smul,Quaternion.imK_add]
    ring_nf <;>simp
theorem actual_BPST_pullback {R:ℝ}(hr:R≠0)(t0 t u:ℝ)(q v:ℍ[ℝ])(hq:Quaternion.normSq q=1)
    (hv:(v*star q).re=0):
    flatA (radius R t0) (position R t q) (tangent R t u q v)=cylinderA R t0 t q v:=by
  unfold flatA cylinderA
  rw [actual_radius R t q hq,actual_tangent_part R t u q v hq hv,
      show qMat (radius R t^2 • (v*star q))=radius R t^2 • qMat (v*star q) by
        exact qMatLin.map_smul' _ _,
      smul_smul,radius_fraction hr]
  congr 1
  ring
def coords(q:ℍ[ℝ]):Fin 4→ℝ:=![q.imI,q.imJ,q.imK,q.re]
def eta(a:Fin 3)(i j:Fin 4):ℝ:=
    if j=3 then (if i.val=a.val then 1 else 0)
    else if i=3 then -(if j.val=a.val then 1 else 0)
    else eps a (Fin.ofNat 3 i.val) (Fin.ofNat 3 j.val)
def ell(a:Fin 3)(x v:ℍ[ℝ]):ℝ:=∑i:Fin 4,∑j:Fin 4,eta a i j*coords v i*coords x j
theorem actual_eta(x v:ℍ[ℝ]):
    imag (star v*x)=∑a:Fin 3,(-ell a x v) • axisQ a:=by
  apply Quaternion.ext <;>
    norm_num [imag,ell,eta,coords,Fin.sum_univ_four,Fin.sum_univ_three,eps,axisQ,Fin.ofNat,
       Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>ring
def generator(a:Fin 3):M:=(1/2:ℝ) • qMat (axisQ a)
theorem actual_cartesian_regular(ρ:ℝ)(x v:ℍ[ℝ]):
    flatA ρ x v=∑a:Fin 3,(2*ell a x v/(Quaternion.normSq x+ρ^2)) • generator a:=by
  unfold flatA generator
  rw [actual_eta]
  have H:qMat (∑a:Fin 3,(-ell a x v) • axisQ a)=
    ∑a:Fin 3,(-ell a x v) • qMat (axisQ a):=by
    change qMatLin _=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact qMatLin.map_smul' _ _
  rw [H,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [smul_smul]
  congr 1
  ring
#print axioms actual_tangent_part
#print axioms actual_BPST_pullback
#print axioms actual_eta
#print axioms actual_cartesian_regular
end AdS5CFT4.Gauge.CylinderSphaleron.Weyl
