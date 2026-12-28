import AdS5CFT4.Gauge.CoulombDiskCurrentMaxwell
/-! Genuine Maxwell divergence in this chart, followed by the
actual positive radial weight and Liouville normal form for both
preserved disk current channels. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskCurrent
open Real
open AdS5CFT4.Moduli.RGWall.Disk.CB

def equation(S K Q:ℝ→ℝ)(ω:ℝ)(x:Point)(j:Ix):ℝ:=
  ∑i:Ix,part (fun y=>density S K Q ω y i j) x i

theorem actual_equation {S K Q P w:ℝ→ℝ}{x:Point}
    (spos:∀z,0<S z)(E:∀z,S z*K z=w z)
    (dQ:∀z,HasDerivAt Q (P z) z){p2 w1:ℝ}
    (dP:HasDerivAt P p2 (x 0))(dw:HasDerivAt w w1 (x 0))(ω:ℝ)(j:Ix):
    equation S K Q ω x j=
      if j=2 then (w (x 0)*p2+w1*P (x 0)+ω^2*w (x 0)*Q (x 0))*cos (ω*x 1) else 0:=by
  unfold equation
  simp_rw [actual_density (spos _) dQ]
  have EE:(fun z=>S z*K z)=w:=funext E
  simp_rw [EE]
  have AA:deriv (fun y=>w (x 0+y)*P (x 0+y)) 0=w1*P (x 0)+w (x 0)*p2:=by
    have A:HasDerivAt (fun z=>w z*P z) (w1*P (x 0)+w (x 0)*p2) (x 0+0):=by simpa using dw.fun_mul dP
    exact (A.comp_const_add (x 0) 0).deriv
  have SS:deriv (fun y:ℝ=>sin (ω*(x 1+y))) 0=ω*cos (ω*x 1):=by
    have J:=((((hasDerivAt_id' (0:ℝ)).const_add (x 1)).const_mul ω).sin)
    simpa [mul_one,add_zero,mul_comm] using J.deriv
  fin_cases j <;>simp [Fin.sum_univ_succ,part,densityModel,deltaShift,AA,SS] <;>ring

def radialScale(L a z:ℝ):ℝ:=exp (AC L a z)
def kinetic4(L a z:ℝ):ℝ:=xc L a z^2
def kinetic2(L a z:ℝ):ℝ:=1/xc L a z^4

theorem actual_four_equation {L a:ℝ}(hl:0<L)(ha:0<a){x:Point}(hz:0<x 0)
    {Q P:ℝ→ℝ}(dQ:∀z,HasDerivAt Q (P z) z){p2:ℝ}(dP:HasDerivAt P p2 (x 0))(ω:ℝ)(j:Ix):
    equation (radialScale L a) (kinetic4 L a) Q ω x j=
      if j=2 then W L a 2 (x 0)*(p2+logW1 L a 2 (x 0)*P (x 0)+ω^2*Q (x 0))*cos (ω*x 1) else 0:=by
  have E(z:ℝ):radialScale L a z*kinetic4 L a z=W L a 2 z:=(original_weights L a z).1.symm
  rw [actual_equation (S:=radialScale L a) (fun _=>exp_pos _) E dQ dP (actual_W hl ha hz 2)]
  split_ifs <;>ring

theorem actual_two_equation {L a:ℝ}(hl:0<L)(ha:0<a){x:Point}(hz:0<x 0)
    {Q P:ℝ→ℝ}(dQ:∀z,HasDerivAt Q (P z) z){p2:ℝ}(dP:HasDerivAt P p2 (x 0))(ω:ℝ)(j:Ix):
    equation (radialScale L a) (kinetic2 L a) Q ω x j=
      if j=2 then W L a (-4) (x 0)*(p2+logW1 L a (-4) (x 0)*P (x 0)+ω^2*Q (x 0))*cos (ω*x 1) else 0:=by
  have E(z:ℝ):radialScale L a z*kinetic2 L a z=W L a (-4) z:=by
    rw [(original_weights L a z).2];unfold kinetic2 radialScale;ring
  rw [actual_equation (S:=radialScale L a) (fun _=>exp_pos _) E dQ dP (actual_W hl ha hz (-4))]
  split_ifs <;>ring

def rescale(L a q z:ℝ):ℝ:=exp (-logW L a q z/2)
def mode(L a q:ℝ)(ψ:ℝ→ℝ)(z:ℝ):ℝ:=rescale L a q z*ψ z
def mode1(L a q:ℝ)(ψ ψ1:ℝ→ℝ)(z:ℝ):ℝ:=
  rescale L a q z*(ψ1 z-logW1 L a q z/2*ψ z)
def mode2(L a q z y y1 y2:ℝ):ℝ:=
  rescale L a q z*(y2-logW1 L a q z*y1+
    (logW1 L a q z^2/4-logW2 L a q z/2)*y)

theorem actual_rescale {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q:ℝ):
    HasDerivAt (rescale L a q) (-logW1 L a q z/2*rescale L a q z) z:=by
  apply (((actual_logW hl ha hz q).neg.div_const 2).exp).congr_deriv
  unfold rescale
  simp only [Pi.neg_apply]
  ring

theorem actual_mode_jets {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q:ℝ)
    {ψ ψ1:ℝ→ℝ}{ψ2:ℝ}(d:HasDerivAt ψ (ψ1 z) z)(d1:HasDerivAt ψ1 ψ2 z):
    HasDerivAt (mode L a q ψ) (mode1 L a q ψ ψ1 z) z ∧
    HasDerivAt (mode1 L a q ψ ψ1) (mode2 L a q z (ψ z) (ψ1 z) ψ2) z:=by
  constructor
  · apply ((actual_rescale hl ha hz q).fun_mul d).congr_deriv
    unfold mode1;ring
  · apply ((actual_rescale hl ha hz q).fun_mul (d1.fun_sub
      (((actual_logW1 hl ha hz q).div_const 2).fun_mul d))).congr_deriv
    unfold mode2;ring

theorem actual_sch_equiv(L a q z ω y y1 y2:ℝ):
    mode2 L a q z y y1 y2+logW1 L a q z*(rescale L a q z*(y1-logW1 L a q z/2*y))+
      ω^2*rescale L a q z*y=0 ↔ y2+(ω^2-schV L a q z)*y=0:=by
  have H:mode2 L a q z y y1 y2+logW1 L a q z*(rescale L a q z*(y1-logW1 L a q z/2*y))+
      ω^2*rescale L a q z*y=
      rescale L a q z*(y2+(ω^2-schV L a q z)*y):=by unfold mode2 schV;ring
  rw [H,mul_eq_zero]
  simp [rescale]

theorem physical_norm(L a q z y:ℝ):
    W L a q z*(rescale L a q z*y)^2=y^2:=by
  unfold W rescale
  rw [mul_pow,←exp_nat_mul]
  norm_num
  rw [←mul_assoc,←exp_add,show logW L a q z+2*(-logW L a q z/2)=0 by ring,exp_zero,one_mul]

#print axioms actual_four_equation
#print axioms actual_two_equation
#print axioms actual_mode_jets
#print axioms actual_sch_equiv
#print axioms physical_norm
end AdS5CFT4.Gauge.CoulombDiskCurrent
