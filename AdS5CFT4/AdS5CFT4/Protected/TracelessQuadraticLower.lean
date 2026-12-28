import AdS5CFT4.Protected.TracelessFourParticleBridge

/-! Actual measured traceless quadratic creation/annihilation adjoint.
The lowering is the original finite-color Laplacian minus the genuine
central derivative square. It commutes with the orthogonal center
projector by measured nondegeneracy. Its values on the raw and
single-particle charge-four operators distinguish a selected 2244
crossed contraction before any free four-point reduction. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr lap centerDeriv cut center_second)
open AdS5CFT4.Protected.GiantHHL.Color (centerAdj zeroTrace)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def lower2 (F:P N):P N:=lap F-C ((N:ℂ)⁻¹)*centerDeriv (centerDeriv F)

theorem lower2_adjoint(hN:0<N)(F G:P N):
 Gaussian.inner (tTrace N 2*F) G=Gaussian.inner F (lower2 G):=by
 rw [t2 hN,sub_mul,Perturbative.BargmannTransport.inner_sub_left,mul_assoc,inner_scalarL]
 rw [TraceSplit.adjoint,show tr N 1^2*F=tr N 1*(tr N 1*F) by ring,centerAdj,centerAdj]
 unfold lower2
 simp only [Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,map_inv₀,map_natCast]

lemma lap_sub(F G:P N):lap (F-G)=lap F-lap G:=by simp [lap,sum_sub_distrib]
lemma lap_scale(c:ℂ)(F:P N):lap (C c*F)=C c*lap F:=by simp [lap,pderiv_C_mul,mul_sum]
lemma center_sub_rule(F G:P N):centerDeriv (F-G)=centerDeriv F-centerDeriv G:=by simp [centerDeriv,sum_sub_distrib]
lemma lower2_sub(F G:P N):lower2 (F-G)=lower2 F-lower2 G:=by
 unfold lower2;rw [lap_sub,center_sub_rule,center_sub_rule];ring
lemma lower2_scale(c:ℂ)(F:P N):lower2 (C c*F)=C c*lower2 F:=by
 unfold lower2;rw [lap_scale,center_scale,center_scale];ring

theorem lower2_project(hN:0<N)(F:P N):
 lower2 (Traceless.project N F)=Traceless.project N (lower2 F):=by
 have H(G:P N):Gaussian.inner G (lower2 (Traceless.project N F))=Gaussian.inner G (Traceless.project N (lower2 F)):=by
  rw [←lower2_adjoint hN,←centered_self_adjoint]
  simp only [map_mul,tTrace,centered_idempotent hN]
  rw [show Traceless.project N (tr N 2)=tTrace N 2 by rfl,lower2_adjoint hN,centered_self_adjoint]
 let W:=lower2 (Traceless.project N F)-Traceless.project N (lower2 F)
 have Z:Gaussian.inner W W=0:=by
  change Gaussian.inner W (lower2 (Traceless.project N F)-Traceless.project N (lower2 F))=_
  rw [Perturbative.BargmannTransport.inner_sub_right,H W,sub_self]
 exact sub_eq_zero.mp ((Gaussian.inner_self_zero_iff _).mp Z)

lemma lower2_raw_four(hN:0<N):lower2 (tTrace N 4)=C (8*(N:ℂ)-12/N)*tTrace N 2:=by
 change lower2 (Traceless.project N (tr N 4))=_
 rw [lower2_project hN]
 unfold lower2
 have L:lap (tr N 4)=C (4:ℂ)*(C (N:ℂ)*tr N 2+tr N 1*tr N 1+tr N 2*C (N:ℂ)):=by
  rw [show lap (tr N 4)=lap (tr N (2+2)) by rfl,cut]
  norm_num [sum_range_succ,zeroTrace,nsmul_eq_mul,map_ofNat] <;>ring
 have D:centerDeriv (centerDeriv (tr N 4))=C (12:ℂ)*tr N 2:=by
  simpa [nsmul_eq_mul,map_ofNat] using (center_second (N:=N) 2)
 rw [L,D]
 simp only [map_sub,map_mul,map_add]
 have A(c:ℂ):Traceless.project N (C c)=C c:=by simp [Traceless.project]
 simp only [A,show Traceless.project N (tr N 1)=tTrace N 1 by rfl,show Traceless.project N (tr N 2)=tTrace N 2 by rfl,trace1_centered hN,zero_mul,add_zero]
 simp [div_eq_mul_inv,map_sub,map_mul,map_ofNat];ring

lemma lower2_double(hN:0<N):lower2 (double2 N)=C (4*((N:ℂ)^2+1))*tTrace N 2:=by
 have E:double2 N=Traceless.project N (tr N 2*tr N 2):=by simp [double2,tTrace]
 rw [E,lower2_project hN]
 unfold lower2
 rw [lap_double,center_double2]
 have L:(4*(N:P N)^2+8)=C (4*(N:ℂ)^2+8):=by simp [map_ofNat]
 rw [L]
 simp only [map_sub,map_mul,map_add]
 have A(c:ℂ):Traceless.project N (C c)=C c:=by simp [Traceless.project]
 simp only [A,show Traceless.project N (tr N 1)=tTrace N 1 by rfl,show Traceless.project N (tr N 2)=tTrace N 2 by rfl,trace1_centered hN,zero_mul,add_zero]
 have U:C ((N:ℂ)⁻¹)*C (N:ℂ)=(1:P N):=by rw [←map_mul,inv_mul_cancel₀ (show (N:ℂ)≠0 by exact_mod_cast hN.ne'),map_one]
 simp only [map_add,map_mul,map_pow,map_ofNat,map_one]
 linear_combination -(4: P N)*tTrace N 2*U

theorem lower2_particle(hN:0<N):lower2 (spo4 N)=0:=by
 unfold spo4
 rw [lower2_sub,lower2_scale,lower2_raw_four hN,lower2_double hN,←mul_assoc,←map_mul,←sub_mul,←map_sub]
 have E:8*(N:ℂ)-12/N-spoCoefficient N*(4*((N:ℂ)^2+1))=0:=by
  unfold spoCoefficient
  field_simp [rank_sum_ne N,show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
 rw [E,map_zero,zero_mul]

#print axioms lower2_adjoint
#print axioms lower2_raw_four
#print axioms lower2_particle
end AdS5CFT4.Protected.OneBridge
