import AdS5CFT4.Moduli.D3EllipsoidJets
import AdS5CFT4.Moduli.D3EllipsoidMetric
/-! Exact area-coordinate reparameterization of the actual six-axis
Coulomb D3 wall. The exterior spatial scale is exactly L²/z²; the
radial coefficient, rather than an arbitrary deformation, is given
by the physical diagonal scalar trace W. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Finset Set Filter
open scoped BigOperators Topology

def areaZ (L:ℝ)(a:R6)(r:ℝ):ℝ:=L^2*exp (-(logQ a r)/2)
def radialB (a:R6)(r:ℝ):ℝ:=(6/W a r)^2

theorem areaZ_pos {L:ℝ}(Lp:0<L)(a:R6)(r:ℝ):0<areaZ L a r:=by
  unfold areaZ;positivity

theorem areaZ_sq (L:ℝ)(a:R6)(r:ℝ):areaZ L a r^2=L^4/q a r:=by
  unfold areaZ
  rw [mul_pow,←exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)* (-(logQ a r)/2) = -(logQ a r) by ring,exp_neg,q_exp]
  ring

theorem areaZ_jet {L r:ℝ}{a:R6}(an:∀ i,0≤a i)(rp:0<r):
    HasDerivAt (areaZ L a) (-areaZ L a r*r*W a r/(6*q a r)) r:=by
  have e: (∑i:Fin 6,2*r/axis a r i)=(2*r/q a r)*W a r:=by
    unfold W
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold eig
    field_simp [(q_pos a r).ne', (axis_pos an rp i).ne'] <;>ring
  have J:=(((logQ_jet an rp).neg.div_const 2).exp.const_mul (L^2))
  apply J.congr_deriv
  rw [e]
  unfold areaZ
  simp only [Pi.neg_apply]
  ring

theorem scalar_trace_ge_six {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):
    6≤W a r:=by
  have S:(∑ i:Fin 6,(b a r i+1))=6:=by
    rw [sum_add_distrib,traceless];simp
  rw [←S,W]
  apply sum_le_sum
  intro i _
  rw [←eig_exp an rp]
  exact add_one_le_exp _

theorem scalar_trace_gt_six {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)
    (neq:∃i j,a i≠a j):6<W a r:=by
  have bz:∃i,b a r i≠0:=by
    by_contra! g
    obtain ⟨i,j,n⟩:=neq
    have E:log (axis a r i)=log (axis a r j):=by
      have A:=g i
      have B:=g j
      unfold b at A B
      linarith
    have eq:=Real.exp_injective (show exp (log (axis a r i))=exp (log (axis a r j)) by rw [E])
    have eq2:axis a r i=axis a r j:=by
      simpa [exp_log (axis_pos an rp i),exp_log (axis_pos an rp j)] using congrArg Real.exp eq
    exact n (by unfold axis at eq2;linarith)
  have S:(∑ i:Fin 6,(b a r i+1))=6:=by
    rw [sum_add_distrib,traceless];simp
  rw [←S,W]
  obtain ⟨i,hi⟩:=bz
  apply sum_lt_sum (fun j _=>by rw [←eig_exp an rp];exact add_one_le_exp _)
  exact ⟨i,mem_univ i,by rw [←eig_exp an rp];exact add_one_lt_exp hi⟩

theorem actual_radialB {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):
    0<radialB a r ∧ radialB a r≤1:=by
  have Wp:0<W a r:=lt_of_lt_of_le (by norm_num) (scalar_trace_ge_six an rp)
  have h:6/W a r≤1:=(div_le_iff₀ Wp).mpr (by simpa using scalar_trace_ge_six an rp)
  have p:0<6/W a r:=by positivity
  unfold radialB
  exact ⟨sq_pos_of_pos p,by nlinarith⟩

theorem strict_radialB {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r)(neq:∃i j,a i≠a j):
    radialB a r<1:=by
  have Wp:0<W a r:=lt_trans (by norm_num) (scalar_trace_gt_six an rp neq)
  have h:6/W a r<1:=(div_lt_iff₀ Wp).mpr (by simpa using scalar_trace_gt_six an rp neq)
  have p:0<6/W a r:=by positivity
  unfold radialB
  nlinarith

theorem areaZ_strict_jet {L r:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(rp:0<r):
    deriv (areaZ L a) r<0:=by
  rw [(areaZ_jet an rp).deriv]
  have h:0<W a r:=lt_of_lt_of_le (by norm_num) (scalar_trace_ge_six an rp)
  have z:=areaZ_pos Lp a r
  have qp:=q_pos a r
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos z) rp) h) (by positivity)

/-- All bilinear tangents of the original metric5 pull back to the
area-coordinate chart with the identical derivative of z. -/
theorem actual_area_coordinate_pullback {L r:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(rp:0<r)
    (v w:FourTangent)(dr dR:ℝ):
    metric5 L a r v w dr dR=
      L^2/areaZ L a r^2*(minkowski4 v w+
        radialB a r*(deriv (areaZ L a) r*dr)*(deriv (areaZ L a) r*dR)):=by
  have z:=areaZ_pos Lp a r
  have h:0<W a r:=lt_of_lt_of_le (by norm_num) (scalar_trace_ge_six an rp)
  unfold metric5 radialB
  rw [(areaZ_jet an rp).deriv]
  have qp:=q_pos a r
  have E:=areaZ_sq L a r
  have A:L^2/areaZ L a r^2=q a r/L^2:=by
    rw [E];field_simp [Lp.ne',qp.ne']
  rw [A,mul_add]
  congr 1
  calc
    _= r^2*dr*dR*L^2/(q a r)^2:=by ring
    _=r^2*dr*dR*(areaZ L a r)^2/(L^2*q a r):=by rw [E];field_simp [Lp.ne',qp.ne']
    _=_:=by field_simp [Lp.ne',qp.ne',h.ne'] <;> ring
  
#print axioms areaZ_jet
#print axioms scalar_trace_gt_six
#print axioms strict_radialB
#print axioms actual_area_coordinate_pullback
end AdS5CFT4.Moduli.Ellipsoid
