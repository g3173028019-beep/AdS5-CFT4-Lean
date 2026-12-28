import AdS5CFT4.Moduli.TenS5ChiralZeroJetAcceleration
import AdS5CFT4.Moduli.TenS5ChiralZeroJetHodge
import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralPhysical
noncomputable section
namespace AdS5CFT4.Moduli.ChiralZeroJetRead
open Finset Matrix ChiralTTGeometry
open ChiralNonroundGeneralMetric (M6 M5 Frame tshape)
open ChiralNonroundGeneralProjection (proj proj_add proj_sub proj_smul actual_preserve proj_mul_left proj_mul_right fmat actual_response_read uOf)
open ChiralNonroundGeneralPhysical (w realQ actual_qRead actual_u_split actual_strain_trace coeff)
open ChiralNonroundGeneralJet (cPath response Δ0 Δpath z0 q rad)
open ChiralZeroJetAcceleration (clock actual_chiral_acc)
open ChiralUniversalMixedHodge (E5 Three)
open ChiralStaticHodge (interior)
open ChiralZeroJetHodge (tr5 accel rho2)
open ChiralNonroundKinetic (ThreeR)
open scoped Matrix BigOperators
def accMat(F:ThreeR)(d s y:Vec)(a:ℝ):M6:=Matrix.of (fun i j=>a*d i*d j*deriv (fun t=>deriv (fun x=>cPath F (fun _ _ _=>0) d s y (clock x) i j) t) 0)
lemma actual_accMat(F:ThreeR)(d s y n:Vec)(hd:∀i,0<d i)(reg:∀t,Δpath d s y t≠0){a:ℝ}(ap:0<a)(ha:a^2=Δ0 d y)(hz:∀i,z0 d y i=a*n i):
 accMat F d s y a=Matrix.of (response F (fun _ _ _=>0) s n (q d s y)):=by
 ext i j;exact actual_chiral_acc F d s y n hd reg ap ha hz i j
lemma actual_rad_add(F:ThreeR)(n v:Vec)(c:ℝ):fmat F (v+c•n)=fmat F v+c•fmat F n:=by
 ext i j;change rad F (v+c•n) i j=_
 simp only [fmat,Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
 unfold rad;have E(k:Axis):(v+c•n) k*F k i j=v k*F k i j+c*(n k*F k i j):=by simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
 simp_rw [E,sum_add_distrib,←mul_sum]
/-- BHS normalized actual acceleration, projected to true orthonormal
sphere tangent. sk and tan are alternating interior form inputs;
frame gives complete tangent projector. -/
theorem actual_projected_acc(F:ThreeR)(d s y n:Vec)(hd:∀i,0<d i)(reg:∀t,Δpath d s y t≠0){a:ℝ}(ap:0<a)(ha:a^2=Δ0 d y)(hz:∀i,z0 d y i=a*n i)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n)
 (sk:(fmat F n)ᵀ= -fmat F n)(tan:n ᵥ* fmat F n=0):
 proj U (accMat F d s y a)=proj U (fmat F (w s n))-(realQ s n)•proj U (fmat F n)-proj U (diagonal s)*proj U (fmat F n)-proj U (fmat F n)*proj U (diagonal s):=by
 obtain ⟨R1,R2⟩:=actual_preserve U n frame (fmat F n) sk tan
 have Z:fmat (fun _ _ _=>0) n=0:=by ext i j;simp [fmat,rad]
 have E:(fun i=>s i*n i)=w s n+realQ s n•n:=actual_u_split s n
 rw [actual_accMat F d s y n hd reg ap ha hz,actual_qRead d s y n ap.ne' ha hz,actual_response_read,Z,zero_add,E,actual_rad_add]
 simp only [proj_add,proj_sub,proj_smul]
 rw [←proj_mul_right U _ _ R1,←proj_mul_left U _ _ R2]
 module
lemma actual_trace_sigma(s n:Vec)(tr:∑i:Axis,s i=0)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n)(σ:E5→ℝ)(eig:proj U (diagonal s)=diagonal σ):tr5 σ= -realQ s n:=by
 have H:=actual_strain_trace s n tr U frame
 change (proj U (diagonal s)).trace= _ at H
 rw [eig,Matrix.trace_diagonal] at H;exact H
def radial5(F:ThreeR)(n:Vec)(U:Frame):E5→E5→ℝ:=fun i j=>proj U (fmat F n) i j
/-- A is actual ambient F restricted to the chosen oriented orthonormal
tangent frame. hA is its multilinear contraction pullback (standard
geometric input). eig chooses tangent symmetric-strain eigenframe;
true trace and actual second C2 derivative independently above. -/
theorem actual_physical_accel(F:ThreeR)(d s y n:Vec)(hd:∀i,0<d i)(reg:∀t,Δpath d s y t≠0){a:ℝ}(ap:0<a)(ha:a^2=Δ0 d y)(hz:∀i,z0 d y i=a*n i)(U:Frame)(frame:U*Uᵀ=1-vecMulVec n n)
 (sk:(fmat F n)ᵀ= -fmat F n)(tan:n ᵥ* fmat F n=0)(σ:E5→ℝ)(eig:proj U (diagonal s)=diagonal σ)(A:Three)
 (hA:∀i j,proj U (fmat F (w s n)) i j=interior (coeff U (w s n)) A i j)(i j:E5):
 proj U (accMat F d s y a) i j=accel σ (coeff U (w s n)) (realQ s n) A (radial5 F n U) i j:=by
 rw [actual_projected_acc F d s y n hd reg ap ha hz U frame sk tan,eig]
 simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,Matrix.mul_diagonal,hA]
 unfold accel rho2 radial5;ring
#print axioms actual_accMat
#print axioms actual_projected_acc
#print axioms actual_trace_sigma
#print axioms actual_physical_accel
end AdS5CFT4.Moduli.ChiralZeroJetRead
