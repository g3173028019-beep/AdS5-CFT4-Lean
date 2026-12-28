import AdS5CFT4.Protected.NormalLinearIsometry
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
noncomputable section
namespace AdS5CFT4.Protected.HalfBPSAllTTStar
open MvPolynomial Finset Complex
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR constant_vac)
open scoped Classical ComplexConjugate
variable {V:Type*}[Fintype V][DecidableEq V]
abbrev P:=MvPolynomial V ℂ
def Q : P (V:=V):=∑i:V,X i^2
def lap(F:P (V:=V)):P (V:=V):=∑i:V,pderiv i (pderiv i F)
@[simp] lemma pderiv_nat (i:V)(n:ℕ):pderiv i (n:P (V:=V))=0:=(pderiv i).map_natCast n
@[simp] lemma pderiv_two (i:V):pderiv i (2:P (V:=V))=0:=by simpa only [Nat.cast_ofNat] using (pderiv i).map_natCast 2
lemma actual_deriv_Q(i:V):pderiv i (Q (V:=V))=2*X i:=by
 unfold Q
 simp only [map_sum,pderiv_pow,pderiv_X,Pi.single_apply,mul_ite,mul_one,mul_zero,pow_one]
 simp [eq_comm]
lemma lap_Q : lap (Q (V:=V))=C (2*(Fintype.card V:ℂ)):=by
 unfold lap;simp_rw [actual_deriv_Q];simp [pderiv_mul,pderiv_X,Pi.single_apply,sum_const,nsmul_eq_mul,map_mul,map_natCast] <;> (try rw [show C (2:ℂ)=(2:P (V:=V)) by exact (map_natCast C 2)]) <;>ring
lemma lap_scale(a:ℂ)(F:P (V:=V)):lap (C a*F)=C a*lap F:=by
 unfold lap;simp only [pderiv_C_mul,←mul_sum]
lemma literal_one_cut(i:V)(F:P (V:=V)):
 pderiv i (pderiv i (Q*F))=2*F+4*(X i*pderiv i F)+Q*pderiv i (pderiv i F):=by
 simp [pderiv_mul,actual_deriv_Q,pderiv_X,Pi.single_apply] <;>ring
lemma literal_Euler(F:P (V:=V)){J:ℕ}(H:F.IsHomogeneous J):
 (∑i:V,X i*pderiv i F)=(J:P (V:=V))*F:=by simpa [nsmul_eq_mul] using H.sum_X_mul_pderiv

theorem actual_lap_raise(F:P (V:=V)){J:ℕ}(H:F.IsHomogeneous J):
 lap (Q*F)=C (2*(Fintype.card V:ℂ)+4*J)*F+Q*lap F:=by
 unfold lap
 simp_rw [literal_one_cut,sum_add_distrib,←mul_sum]
 rw [literal_Euler F H,sum_const,card_univ,nsmul_eq_mul]
 simp only [map_add,map_mul,map_ofNat,map_natCast];ring

theorem actual_Q_adj(F G:P (V:=V)):Gaussian.inner (Q*F) G=Gaussian.inner F (lap G):=by
 unfold Q lap
 rw [sum_mul,inner_sum_left,inner_sum_right]
 apply sum_congr rfl;intro i _
 rw [pow_two,mul_assoc,actual_adjoint,actual_adjoint]
lemma actual_Q_norm:Gaussian.inner (Q (V:=V)) Q=2*(Fintype.card V:ℂ):=by
 calc _=Gaussian.inner (1:P (V:=V)) (lap (Q (V:=V))):=by simpa using actual_Q_adj (1:P (V:=V)) Q
      _=_:=by rw [lap_Q];simpa using (constant_vac (κ:=V) (1:ℂ) (C (2*(Fintype.card V:ℂ))))

def raise(a:ℝ)(F:P (V:=V)):P (V:=V):=C (a:ℂ)*(Q*F)
def lower(a:ℝ)(F:P (V:=V)):P (V:=V):=C (a:ℂ)*lap F
def comm(a:ℝ)(F:P (V:=V)):P (V:=V):=lower a (raise a F)-raise a (lower a F)
def g22(a:ℝ):ℂ:=Gaussian.inner (C (a:ℂ)*Q (V:=V)) (C (a:ℂ)*Q (V:=V))
theorem actual_adjoint_scaled(a:ℝ)(F G:P (V:=V)):Gaussian.inner (raise a F) G=Gaussian.inner F (lower a G):=by
 unfold raise lower;rw [inner_scalarL,actual_Q_adj,inner_scalarR,Complex.conj_ofReal]
theorem actual_comm(a:ℝ)(F:P (V:=V)){J:ℕ}(H:F.IsHomogeneous J):
 comm a F=C ((a:ℂ)^2*(2*(Fintype.card V:ℂ)+4*J))*F:=by
 unfold comm raise lower
 rw [lap_scale,actual_lap_raise F H];simp only [map_mul,map_pow];ring
lemma actual_g22(a:ℝ):g22 (V:=V) a=2*(Fintype.card V:ℂ)*(a:ℂ)^2:=by
 unfold g22;rw [inner_scalarL,inner_scalarR,actual_Q_norm,Complex.conj_ofReal];ring
/-- Physical Eq(3.29), R=2J, color dimension d>0, arbitrary same-charge state. -/
def tensor(a:ℝ)(J:ℕ)(F:P (V:=V)):P (V:=V):= -comm a F+C (g22 (V:=V) a*(1+(2*(J:ℂ))/(Fintype.card V:ℂ)))*F
theorem ttstar_zero(a:ℝ)(hd:0<Fintype.card V)(F:P (V:=V)){J:ℕ}(H:F.IsHomogeneous J):tensor a J F=0:=by
 unfold tensor;rw [actual_comm a F H,actual_g22]
 have D:(Fintype.card V:ℂ)≠0:=by exact_mod_cast hd.ne'
 have E:2*(Fintype.card V:ℂ)*(a:ℂ)^2*(1+(2*(J:ℂ))/(Fintype.card V:ℂ))=(a:ℂ)^2*(2*(Fintype.card V:ℂ)+4*J):=by field_simp [D] <;>ring
 rw [E];ring
/-- y=Im τ, scalar marginal-descendant convention g22=Gττbar/192. -/
theorem physical_g22(y:ℝ)(hy:0<y):g22 (V:=V) (1/(4*y))=(Fintype.card V:ℂ)/(8*(y:ℂ)^2):=by
 rw [actual_g22];push_cast
 field_simp [show (y:ℂ)≠0 by exact_mod_cast hy.ne'] <;>ring
/-- The externally known marginal normalization is 96c/y² with c=d/4. -/
theorem physical_Zamolodchikov(y:ℝ)(hy:0<y):192*g22 (V:=V) (1/(4*y))=96*((Fintype.card V:ℂ)/4)/(y:ℂ)^2:=by
 rw [physical_g22 y hy];field_simp [show (y:ℂ)≠0 by exact_mod_cast hy.ne'] <;>ring
#print axioms actual_lap_raise
#print axioms actual_Q_adj
#print axioms actual_Q_norm
#print axioms actual_comm
#print axioms ttstar_zero
#print axioms physical_Zamolodchikov
end AdS5CFT4.Protected.HalfBPSAllTTStar
