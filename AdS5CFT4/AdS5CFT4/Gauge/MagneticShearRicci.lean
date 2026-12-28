import AdS5CFT4.Gauge.MagneticShearChristoffels
/-! # Mixed original Ricci row before imposing a shear wave equation
This uses Γ and its genuine coordinate derivative slots, not a massless
scalar or Maxwell equation postulate. Only two derivative rows survive
in a translation-invariant shear. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open VectorKomar
def originalRicci (d:Jet) (D:J→Conn J):=∑j:J,JG d shear j*ricci (conn d) D none j
def derivativeTerm (d:Jet) (D:J→Conn J):=∑a:J,(D a a shear none-d.H*D a a none none)
private theorem project (d:Jet) (f:J→ℝ):(∑j:J,JG d shear j*f j)=(f shear-d.H*f none)/d.w^2:=by
  norm_num [JG,shear,inverse,baseInv,low,Fintype.sum_option,Fin.sum_univ_four];ring
theorem original_row {d:Jet} (n:d.n≠0) (w:d.w≠0) (p:d.p≠0) (q:d.q≠0) (D:J→Conn J):
    originalRicci d D=(derivativeTerm d D-traceR d*d.q^2*d.r/2+
      d.r*d.q^2*(d.wr/d.w+d.qr/d.q))/(d.w^2):=by
  have R (a:J):row (conn d) D none a shear-d.H*row (conn d) D none a none=
      D a a shear none-d.H*D a a none none+
      tr (conn d) a*(conn d a shear none-d.H*conn d a none none)-
      ∑b:J,conn d a b none*(conn d b a shear-d.H*conn d b a none):=by
    unfold row;simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.mul_sum]
    have k1:(∑b:J,conn d b a shear*conn d a b none)=∑b:J,conn d a b none*conn d b a shear:=by simp_rw [mul_comm]
    have k2:(∑b:J,d.H*(conn d b a none*conn d a b none))=∑b:J,conn d a b none*(d.H*conn d b a none):=by
      apply Finset.sum_congr rfl;intro b _;ring
    rw [k1,k2];ring
  have T:(∑a:J,tr (conn d) a*(conn d a shear none-d.H*conn d a none none))= -traceR d*d.q^2*d.r/2:=by
    simp_rw [trace_connection n w p q,(connection_pairs n w p q _ _).1]
    simp [ite_mul,rad,shear,Y,no];ring
  rw [originalRicci,project];unfold ricci
  rw [Finset.mul_sum,←Finset.sum_sub_distrib];simp_rw [R]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,derivativeTerm]
  rw [T,quadratic n w p q];ring

/-- Torsion-free mixed source is exactly zero; the trace-reversed cosmological
and Maxwell-trace terms are diagonal after raising. -/
theorem completed_mixed_equation (c:Channel) {d:Jet} (n:d.n≠0) (w:d.w≠0) (p:d.p≠0) (q:d.q≠0)
    (D:J→Conn J) (B:ℝ):originalRicci d D=(∑j:J,Fup c B d.n d.w d.p d.q d.H shear j*field c B none j)/2 ↔
    derivativeTerm d D-traceR d*d.q^2*d.r/2+d.r*d.q^2*(d.wr/d.w+d.qr/d.q)=0:=by
  rw [show (∑j:J,Fup c B d.n d.w d.p d.q d.H shear j*field c B none j)=0 from (magnetic_shear_force c B d.n d.w d.p d.q d.H).1,
    original_row n w p q,zero_div,div_eq_zero_iff];simp [w]
#print axioms original_row
#print axioms completed_mixed_equation
end AdS5CFT4.Gauge.MagneticShear
