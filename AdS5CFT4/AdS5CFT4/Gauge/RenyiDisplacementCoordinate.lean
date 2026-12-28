import AdS5CFT4.Gauge.RenyiDisplacementGeometry
import AdS5CFT4.Localization.ReplicaBlackHole
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Exact horizon-fixed coordinate t=s/r² with s=x_n²,
δ=s−1. The physical smooth period n is independently determined
by the replica bolt. The selected original tensor equation
has a regular-singular exponent n/2 at t=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.RenyiDisplacement
open Real AdS5CFT4.Localization.ReplicaBlackHole
def tCoord(s r:ℝ):ℝ:=s/r^2
def tempFactor(s t:ℝ):ℝ:=s+(s-1)*t
def rawRadial(s t k d dd:ℝ):ℝ:=
  let F:=tempFactor s t
  4*t*(1-t)^2*F^2*dd-4*(1-t)*F*(s+(s-1)*t^2)*d-(s+(1-t)*F)*k
lemma physical_t_jet {s r:ℝ}(hr:0<r):HasDerivAt (tCoord s) (-2*s/r^3) r:=by
  unfold tCoord
  apply ((hasDerivAt_const r s).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')).congr_deriv
  field_simp [hr.ne'];ring
lemma physical_t_second {s r:ℝ}(hr:0<r):HasDerivAt (fun r=> -2*s/r^3) (6*s/r^4) r:=by
  apply ((hasDerivAt_const r (-2*s)).div (hasDerivAt_pow 3 r) (pow_ne_zero _ hr.ne')).congr_deriv
  field_simp [hr.ne'];ring
lemma pulled_lapse {s r:ℝ}(hs:0<s)(hr:0<r):
    f (s*(s-1)) r=(1-tCoord s r)*tempFactor s (tCoord s r)/(tCoord s r):=by
  unfold tCoord tempFactor f
  field_simp [hs.ne',hr.ne'];ring
lemma factor_positive {s t:ℝ}(hs:1/2<s)(ht:0<t)(h1:t<1):0<tempFactor s t:=by
  unfold tempFactor
  rw [show s+(s-1)*t=(1-t)*s+t*(2*s-1) by ring]
  exact add_pos (mul_pos (sub_pos.mpr h1) (by linarith)) (mul_pos ht (by linarith))
theorem actual_coordinate_equivalence {s r:ℝ}(hs:1/2<s)(hr:0<r)(horizon:s<r^2)
    (k d dd:ℝ):
    sourceOp r (f (s*(s-1)) r) (fd (s*(s-1)) r)
      k (-2*s/r^3*d) (4*s^2/r^6*dd+6*s/r^4*d)=
    rawRadial s (tCoord s r) k d dd/(r^2*(1-tCoord s r)*tempFactor s (tCoord s r)):=by
  have sp:0<s:=by linarith
  have T:0<tCoord s r:=by unfold tCoord;positivity
  have H:tCoord s r<1:=by unfold tCoord;exact (div_lt_one (sq_pos_of_pos hr)).mpr horizon
  have F:=factor_positive hs T H
  have F0:0<f (s*(s-1)) r:=by rw [pulled_lapse sp hr];positivity
  unfold sourceOp
  rw [pulled_lapse sp hr]
  unfold fd rawRadial
  field_simp [hr.ne',T.ne',show 1-tCoord s r≠0 by linarith,F.ne']
  unfold tCoord tempFactor
  field_simp [hr.ne',sp.ne']
  ring

/-- Frobenius factor K=(1−t)^N W, N=n/2. All terms follow
by actual ordinary product and power derivatives of K. -/
def redA(s t:ℝ):ℝ:=4*t*(1-t)^2*(tempFactor s t)^2
def redB(s N t:ℝ):ℝ:=
    -4*(1-t)*tempFactor s t*(s+(s-1)*t^2+2*t*tempFactor s t*N)
def redC(s N t:ℝ):ℝ:=
    4*t*(tempFactor s t)^2*N*(N-1)+4*tempFactor s t*(s+(s-1)*t^2)*N-
      (s+(1-t)*tempFactor s t)
def reduced(s N t W WD WDD:ℝ):ℝ:=redA s t*WDD+redB s N t*WD+redC s N t*W

def kJet(N t W WD:ℝ):ℝ:=(1-t)^N*(WD-N/(1-t)*W)
def kJet2(N t W WD WDD:ℝ):ℝ:=
  (1-t)^N*(WDD-2*N/(1-t)*WD+N*(N-1)/(1-t)^2*W)
theorem actual_Frobenius_factor {t:ℝ}(ht:t<1)(s N W WD WDD:ℝ):
    rawRadial s t ((1-t)^N*W) (kJet N t W WD) (kJet2 N t W WD WDD)=
      (1-t)^N*reduced s N t W WD WDD:=by
  unfold rawRadial kJet kJet2 reduced redA redB redC
  field_simp [sub_ne_zero.mpr ht.ne']
  ring
theorem true_factor_jet {N t:ℝ}(ht:t<1){W:ℝ→ℝ}{WD:ℝ}(hd:HasDerivAt W WD t):
    HasDerivAt (fun t=>(1-t)^N*W t) (kJet N t (W t) WD) t:=by
  have B:=sub_pos.mpr ht
  have D:=((Real.hasDerivAt_rpow_const (p:=N) (Or.inl B.ne')).comp t ((hasDerivAt_id t).const_sub 1)).mul hd
  apply D.congr_deriv
  unfold kJet
  simp only [Function.comp_apply,Pi.mul_apply,id_eq]
  rw [rpow_sub B,rpow_one]
  ring
theorem true_factor_second {N t:ℝ}(ht:t<1){W WD:ℝ→ℝ}{WDD:ℝ}
    (hd:HasDerivAt W (WD t) t)(hd2:HasDerivAt WD WDD t):
    HasDerivAt (fun t=>kJet N t (W t) (WD t)) (kJet2 N t (W t) (WD t) WDD) t:=by
  have B:=sub_pos.mpr ht
  have A:HasDerivAt (fun t=>N/(1-t)) (N/(1-t)^2) t:=by
    apply ((hasDerivAt_const t N).div ((hasDerivAt_id t).const_sub 1) B.ne').congr_deriv
    simp only [id_eq]
    field_simp [B.ne'];ring
  have D:=((Real.hasDerivAt_rpow_const (p:=N) (Or.inl B.ne')).comp t ((hasDerivAt_id t).const_sub 1)).mul (hd2.sub (A.mul hd))
  apply D.congr_deriv
  unfold kJet2
  simp only [Function.comp_apply,Pi.mul_apply,Pi.sub_apply,id_eq]
  rw [rpow_sub B,rpow_one]
  field_simp [B.ne']
  ring
theorem actual_bolt_indicial {n:ℝ}(hn:0<n):
    redC ((H n)^2) (n/2) 1=0:=by
  unfold redC tempFactor
  have E:=smooth_eq hn
  have P:=congrArg (fun r:ℝ=>r^2) E
  linear_combination P

#print axioms actual_coordinate_equivalence
#print axioms true_factor_second
#print axioms actual_bolt_indicial
end AdS5CFT4.Gauge.RenyiDisplacement
