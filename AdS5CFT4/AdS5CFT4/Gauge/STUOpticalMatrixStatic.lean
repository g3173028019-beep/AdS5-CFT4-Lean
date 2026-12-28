import AdS5CFT4.Gauge.STUOpticalMatrixWeight
/-! Compact actual static first/second radial equations of the
full three-current STU system. Crucial identity: all entries
of K S′ have the same radial profile times b_i b_j, so the
large matrix mass is removed by a true invertible static frame. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Set Matrix Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
abbrev black:=STURCurrentMode.black
abbrev mass:=STURCurrentMode.mass
theorem black_read(P:Params)(u:ℝ):
    black P.Q P.h u=P.h*(G P u-G P 1*u^4)/sqrt (G P u):=by
  unfold black STURCurrentMode.black STUTensor.lapseC G
  rw [STUTensor.compact_lapse_factored]
  norm_num;ring
theorem horizonMass_read(P:Params):horizonM P.Q P.h=P.h^4*G P 1:=by
  unfold horizonM G STUTensor.g AdS5CFT4.Moduli.STU.P B STUTensor.a
  field_simp [P.hp.ne'] <;>ring
theorem K_read(P:Params){u:ℝ}(hu:0<u)(i:I):
    STURCurrentMode.K P.Q P.h u i=weightBar P u i/u*black P.Q P.h u:=by
  rw [weightBar_actual]
  have E:=STURCurrentMode.αbar_actual P.Q P.h hu.ne' i
  unfold STURCurrentMode.K
  rw [←E]
  field_simp [hu.ne']
theorem KSD(P:Params){u:ℝ}(hu:0<u)(i j:I):
    STURCurrentMode.K P.Q P.h u i*SD P u i j=
      b P i*b P j*(G P 1*u^4/G P u-1):=by
  rw [K_read P hu]
  have H:=weighted_SD P u i j
  calc
    _=black P.Q P.h u/u*(weightBar P u i*SD P u i j):=by ring
    _=_:=by
      rw [H,black_read]
      have N:0<sqrt (G P u):=sqrt_pos.mpr (Gpos P u)
      field_simp [P.hp.ne',hu.ne',N.ne',(Gpos P u).ne']
      rw [Real.sq_sqrt (Gpos P u).le]
      ring
theorem overlap_S(P:Params)(u:ℝ)(j:I):∑i:I,b P i*S P u i j=b P j*den P u:=by
  unfold S den
  simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul]
  have E:∑i:I,b P i*(1:Mat) i j=b P j:=by simp [Matrix.one_apply]
  rw [E]
  ring
theorem den_read(P:Params)(u:ℝ):
    den P u=1-u*GD P u/(4*G P u):=by
  have E(i:I):b P i*v P u i=STUTensor.a P.Q P.h i*u^2/(2*(1+STUTensor.a P.Q P.h i*u^2)):=by
    rw [overlap_identity,Hrelation]
    unfold STURCurrentMode.H STUTensor.a
    have Z:0<P.h^2+P.Q i*u^2:=Hbpos P u i
    unfold Hb at Z
    field_simp [P.hp.ne',Z.ne'] <;>ring
  unfold den
  simp_rw [E]
  simp only [Fin.sum_univ_three]
  let a0:=STUTensor.a P.Q P.h 0
  let a1:=STUTensor.a P.Q P.h 1
  let a2:=STUTensor.a P.Q P.h 2
  let H0:=1+a0*u^2
  let H1:=1+a1*u^2
  let H2:=1+a2*u^2
  have Z(i:I):0<1+STUTensor.a P.Q P.h i*u^2:=by
    unfold STUTensor.a;positivity [P.qp i]
  have Z0:H0≠0:=(Z 0).ne'
  have Z1:H1≠0:=(Z 1).ne'
  have Z2:H2≠0:=(Z 2).ne'
  have F:a0*u^2/(2*H0)+a1*u^2/(2*H1)+a2*u^2/(2*H2)=
      (a0*u^2*H1*H2+a1*u^2*H0*H2+a2*u^2*H0*H1)/(2*H0*H1*H2):=by
    field_simp [Z0,Z1,Z2] <;>ring
  change 1-(a0*u^2/(2*H0)+a1*u^2/(2*H1)+a2*u^2/(2*H2))=1-u*GD P u/(4*(H0*H1*H2))
  rw [F]
  have D:4*(H0*H1*H2)=2*(2*H0*H1*H2):=by ring
  rw [D]
  field_simp [Z0,Z1,Z2]
  unfold GD STUTensor.s1 STUTensor.s2 STUTensor.s3 H0 H1 H2 a0 a1 a2
  ring
theorem static_flux_jet(P:Params)(u:ℝ)(i j:I):
    HasDerivAt (fun t=>b P i*b P j*(G P 1*t^4/G P t-1))
      (mass P.Q P.h u*b P i*(∑l:I,b P l*S P u l j)) u:=by
  apply (((((hasDerivAt_pow 4 u).const_mul (G P 1)).div (Gjet P u) (Gpos P u).ne').sub_const 1).const_mul
    (b P i*b P j)).congr_deriv
  rw [overlap_S,den_read]
  unfold mass STURCurrentMode.mass
  rw [horizonMass_read]
  change _=4*(P.h^4*G P 1)*u^3/(P.h^4*G P u)*b P i*(b P j*(1-u*GD P u/(4*G P u)))
  field_simp [P.hp.ne',(Gpos P u).ne'];ring
theorem actual_static_equation(P:Params){u:ℝ}(hu:0<u)(i j:I):
    HasDerivAt (fun t=>STURCurrentMode.K P.Q P.h t i*SD P t i j)
      (mass P.Q P.h u*b P i*(∑l:I,b P l*S P u l j)) u:=by
  apply (static_flux_jet P u i j).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hu] with t ht
  exact KSD P ht i j
theorem actual_static_symmetry(P:Params){u:ℝ}(hu:0<u)(i j:I):
    (∑l:I,S P u l i*STURCurrentMode.K P.Q P.h u l*SD P u l j)=
      (∑l:I,SD P u l i*STURCurrentMode.K P.Q P.h u l*S P u l j):=by
  have L(l:I):S P u l i*STURCurrentMode.K P.Q P.h u l*SD P u l j=
      black P.Q P.h u/u*(S P u l i*weightBar P u l*SD P u l j):=by rw [K_read P hu];ring
  have R(l:I):SD P u l i*STURCurrentMode.K P.Q P.h u l*S P u l j=
      black P.Q P.h u/u*(SD P u l i*weightBar P u l*S P u l j):=by rw [K_read P hu];ring
  simp_rw [L,R,←Finset.mul_sum]
  rw [weighted_static_symmetry]
#print axioms actual_static_equation
#print axioms actual_static_symmetry
end AdS5CFT4.Gauge.STUOptical
