import AdS5CFT4.Moduli.TenS5ChiralHermitianTensorGram
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHermitianHessian
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource
open AdS5CFT4.Moduli.ChiralBreathingPage (Sphere yOf real_coord)
open AdS5CFT4.Protected.RoundFive (mean harmonic scalar mean_sum mean_smul)
open AdS5CFT4.Protected.HopfAmbient (harmonic_cont coord_cont actual_covariance mean_add_ground)
open scoped BigOperators
def hr(A:AData)(i k:Axis)(s:Sphere):ℂ:=harmonic (fun a=>(alpha A a i k:ℂ)) s
def hb(A:AData)(i k:Axis)(s:Sphere):ℂ:=harmonic (fun a=>(beta A a i k:ℂ)) s
def measuredS(A:AData)(i j:Axis)(s:Sphere):ℂ:=∑k:Axis,(hr A i k s*hr A j k s+hb A i k s*hb A j k s)
lemma measured_cont(A:AData)(i j:Axis):Continuous (measuredS A i j):=by
 unfold measuredS;exact continuous_finsetSum _ fun k _=> ((harmonic_cont _).mul (harmonic_cont _)).add ((harmonic_cont _).mul (harmonic_cont _))
lemma actual_measured_binding(A:AData)(i j:Axis)(s:Sphere):measuredS A i j s=(rawS A (yOf s) i j:ℂ):=by
 have R (a k:Axis):hr A a k s=(rA A (yOf s) a k:ℂ):=by unfold hr harmonic scalar rA;push_cast;simp_rw [real_coord];apply sum_congr rfl;intro z _;ring
 have B (a k:Axis):hb A a k s=(rB A (yOf s) a k:ℂ):=by unfold hb harmonic scalar rB;push_cast;simp_rw [real_coord];apply sum_congr rfl;intro z _;ring
 unfold measuredS rawS;simp_rw [R,B];push_cast <;> rfl
lemma actual_meanS(A:AData)(i j:Axis):mean (measuredS A i j)=((ambientS A i j:ℝ):ℂ)/6:=by
 let f (k:Axis)(s:Sphere):ℂ:=hr A i k s*hr A j k s+hb A i k s*hb A j k s
 change mean (fun s=>∑k:Axis,f k s)=_
 have cf (k:Axis):Continuous (f k):=by unfold f hr hb;exact ((harmonic_cont _).mul (harmonic_cont _)).add ((harmonic_cont _).mul (harmonic_cont _))
 rw [mean_sum Finset.univ f (fun k _=>cf k)]
 have H (k:Axis):mean (f k)=(∑a:Axis,((alpha A a i k*alpha A a j k+beta A a i k*beta A a j k:ℝ):ℂ))/6:=by
  let r (s:Sphere):ℂ:=hr A i k s*hr A j k s
  let b (s:Sphere):ℂ:=hb A i k s*hb A j k s
  change mean (fun s=>r s+b s)=_
  rw [mean_add_ground r b (by unfold r hr;exact (harmonic_cont _).mul (harmonic_cont _)) (by unfold b hb;exact (harmonic_cont _).mul (harmonic_cont _))]
  unfold r b hr hb
  rw [actual_covariance,actual_covariance]
  unfold scalar;push_cast;rw [←add_div,←sum_add_distrib]
 simp_rw [H];rw [←sum_div,sum_comm];unfold ambientS;push_cast <;> rfl
lemma actual_measured_trace(A:AData)(s:Sphere):(∑i:Axis,measuredS A i i s)=((2*mag2 A:ℝ):ℂ):=by
 have H:=congrArg (fun z:ℝ=>(z:ℂ)) (actual_traceS A (yOf s))
 rw [actual_unit_radial _ _ (actual_measured_unit s)] at H
 push_cast at H
 simp_rw [actual_measured_binding]
 simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using H
def contractM(A:AData)(M:Axis→Axis→ℂ)(s:Sphere):ℂ:=∑i:Axis,∑j:Axis,M i j*measuredS A i j s
lemma contract_cont(A:AData)(M:Axis→Axis→ℂ):Continuous (contractM A M):=by
 unfold contractM;exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>continuous_const.mul (measured_cont A i j)
lemma quad_cont(M:Axis→Axis→ℂ):Continuous (quad M):=by
 unfold quad;exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>continuous_const.mul ((coord_cont i).mul (coord_cont j))
lemma actual_contract_mean(A:AData)(M:Axis→Axis→ℂ):mean (contractM A M)=(mag2 A:ℂ)/3*(∑i:Axis,M i i):=by
 let f (i j:Axis)(s:Sphere):ℂ:=M i j*measuredS A i j s
 have C (i j:Axis):Continuous (f i j):=continuous_const.mul (measured_cont A i j)
 change mean (fun s=>∑i:Axis,∑j:Axis,f i j s)=_
 rw [mean_sum _ _ (fun i _=>continuous_finsetSum _ fun j _=>C i j)]
 have H (i:Axis):mean (fun s=>∑j:Axis,f i j s)=((mag2 A:ℂ)/3)*M i i:=by
  rw [mean_sum _ _ (fun j _=>C i j)];unfold f
  simp_rw [mean_smul,actual_meanS,actual_ambientS]
  push_cast
  have E (j:Axis):M i j*(2*(mag2 A:ℂ)*(delta i j:ℂ)/6)=if i=j then (mag2 A:ℂ)/3*M i i else 0:=by
   by_cases h:i=j <;>simp [delta,h] <;>ring
  simp_rw [E];simp
 simp_rw [H,←mul_sum]
/-- Actual round Hessian of Y_M=yᵀMy, contracted against tangent S:
 Hess_S Y_M=2PMP−2Y_M P (unit round projected connection input).
 Standard 5d Hodge norm relation gives internal G3 tracefree
stress as a linear combination of such S for α and derivatives. -/
def hessianPair(A:AData)(M:Axis→Axis→ℂ)(s:Sphere):ℂ:=2*contractM A M s-2*quad M s*(∑i:Axis,measuredS A i i s)
theorem actual_hessian_20_zero(A:AData)(M:Axis→Axis→ℂ)(ht:(∑i:Axis,M i i)=0):mean (hessianPair A M)=0:=by
 have E:hessianPair A M=fun s=>2*contractM A M s+(-(4*(mag2 A:ℂ)))*quad M s:=by
  funext s;unfold hessianPair;rw [actual_measured_trace];push_cast;ring
 rw [E]
 let g:Sphere→ℂ:=fun s=>(2:ℂ)*contractM A M s
 let h:Sphere→ℂ:=fun s=>-(4*(mag2 A:ℂ))*quad M s
 have Cg:Continuous g:=by unfold g;exact (continuous_const:Continuous (fun _:Sphere=>(2:ℂ))).mul (contract_cont A M)
 have Ch:Continuous h:=by unfold h;exact (continuous_const:Continuous (fun _:Sphere=>-(4*(mag2 A:ℂ)))).mul (quad_cont M)
 change mean (fun s=>g s+h s)=0
 rw [mean_add_ground g h Cg Ch]
 have G:mean g=2*mean (contractM A M):=by unfold g;exact mean_smul 2 (contractM A M)
 have J:mean h=-(4*(mag2 A:ℂ))*mean (quad M):=by unfold h;exact mean_smul (-(4*(mag2 A:ℂ))) (quad M)
 rw [G,J,actual_contract_mean,actual_quad_mean,ht];ring
#print axioms actual_ambientS
#print axioms actual_traceS
#print axioms actual_meanS
#print axioms actual_measured_trace
#print axioms actual_hessian_20_zero
end AdS5CFT4.Moduli.ChiralHermitianHessian
