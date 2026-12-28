import AdS5CFT4.Gauge.IIBKKTensorRR
import AdS5CFT4.Gauge.KKNonlinearTData
import AdS5CFT4.Gauge.KKNonAbelianScalarTrace
import AdS5CFT4.Gauge.KKNonAbelianCovariantForms
import AdS5CFT4.Gauge.SO6CovariantCalculus
/-! Actual horizontal scalar deformation of the original
non-diagonal T-dependent S5 metric. At a horizontal tangent
the angular coordinate and horizontal-Lie-transported tangent
vectors have derivative -B times themselves, as independently
derived from DY=dY+BY. This gives true ordinary derivatives
of the original warped scalar quadratic and fibre pair.
No application of the ROUND submersion identities to warped T. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open AdS5CFT4.Gauge.IIBLinear (EntryJet actual_inverse_derivative)
open scoped BigOperators

def horizontalScalar(B Ts Td:Mat):Mat:=covPart B Ts Td

theorem actual_rotating_pair_jet {S:ℝ→Mat}{u v:ℝ→Vec}{dS B:Mat}{t:ℝ}
    (hB:skew B)(hS:EntryJet S dS t)
    (hu:∀i,HasDerivAt (fun z=>u z i) (-action B (u t) i) t)
    (hv:∀i,HasDerivAt (fun z=>v z i) (-action B (v t) i) t):
    HasDerivAt (fun z=>matPair (S z) (u z) (v z))
      (matPair (horizontalScalar B (S t) dS) (u t) (v t)) t:=by
  have J:=actual_pair_jet (S:=S) (u:=u) (v:=v)
    (S0:=S t) (u0:=u t) (v0:=v t) (dS:=dS)
    (du:=-action B (u t)) (dv:=-action B (v t)) (t:=t) hS hu hv rfl rfl rfl
  apply J.congr_deriv
  unfold horizontalScalar
  rw [actual_covPart_pair _ _ _ hB]
  unfold matPair action dot
  simp only [Matrix.mulVec_neg,Pi.neg_apply,neg_mul,mul_neg,Finset.sum_neg_distrib]
  ring

theorem actual_horizontal_delta_jet {Ts:ℝ→Mat}{y:ℝ→Vec}{Td B:Mat}{t:ℝ}
    (hB:skew B)(hT:EntryJet Ts Td t)
    (hy:∀i,HasDerivAt (fun z=>y z i) (-action B (y t) i) t):
    HasDerivAt (fun z=>delta (Ts z) (y z)) (delta (horizontalScalar B (Ts t) Td) (y t)) t:=
  actual_rotating_pair_jet hB hT hy hy

theorem horizontal_inverse_cov {Ts:Mat}(hn:Ts.det≠0)(B Td:Mat):
    horizontalScalar B Ts⁻¹ (-Ts⁻¹*Td*Ts⁻¹)= -Ts⁻¹*(horizontalScalar B Ts Td)*Ts⁻¹:=by
  simpa [horizontalScalar,covPart,matrixBracket,AdS5CFT4.Gauge.SO6.cov,
    AdS5CFT4.Gauge.SO6.bracket] using
    AdS5CFT4.Gauge.SO6.actual_cov_inverse hn 1 B Td

theorem actual_horizontal_inverse_pair_jet {Ts:ℝ→Mat}{u v:ℝ→Vec}{Td B:Mat}{t:ℝ}
    (hB:skew B)(hT:EntryJet Ts Td t)(hn:(Ts t).det≠0)
    (hu:∀i,HasDerivAt (fun z=>u z i) (-action B (u t) i) t)
    (hv:∀i,HasDerivAt (fun z=>v z i) (-action B (v t) i) t):
    HasDerivAt (fun z=>matPair ((Ts z)⁻¹) (u z) (v z))
      (matPair (-(Ts t)⁻¹*(horizontalScalar B (Ts t) Td)*(Ts t)⁻¹) (u t) (v t)) t:=by
  have J:=actual_rotating_pair_jet hB (actual_inverse_derivative hT hn) hu hv
  rw [horizontal_inverse_cov hn] at J
  exact J

def fibrePair(L:ℝ)(Ts:Mat)(y u v:Vec):ℝ:=L^2/(sqrt (delta Ts y))*matPair Ts⁻¹ u v

theorem actual_horizontal_fibre_jet {Ts:ℝ→Mat}{y u v:ℝ→Vec}{Td B:Mat}{t:ℝ}
    (hB:skew B)(hT:EntryJet Ts Td t)(hn:(Ts t).det≠0)
    (d:0<delta (Ts t) (y t))
    (hy:∀i,HasDerivAt (fun z=>y z i) (-action B (y t) i) t)
    (hu:∀i,HasDerivAt (fun z=>u z i) (-action B (u t) i) t)
    (hv:∀i,HasDerivAt (fun z=>v z i) (-action B (v t) i) t)(L:ℝ):
    let P:=horizontalScalar B (Ts t) Td
    HasDerivAt (fun z=>fibrePair L (Ts z) (y z) (u z) (v z))
      (L^2/sqrt (delta (Ts t) (y t))*
        (matPair (-(Ts t)⁻¹*P*(Ts t)⁻¹) (u t) (v t)-
          delta P (y t)/(2*delta (Ts t) (y t))*matPair ((Ts t)⁻¹) (u t) (v t))) t:=by
  dsimp
  have D:=actual_horizontal_delta_jet hB hT hy
  have S:=D.sqrt d.ne'
  have K:=actual_horizontal_inverse_pair_jet hB hT hn hu hv
  have J:=((hasDerivAt_const t (L^2)).div S (sqrt_ne_zero'.mpr d)).fun_mul K
  unfold fibrePair
  apply J.congr_deriv
  simp only [Pi.div_apply,zero_mul,zero_sub,sq_sqrt d.le]
  have Q:=sq_sqrt d.le
  field_simp [sqrt_ne_zero'.mpr d,d.ne']
  ring

theorem horizontal_scalar_trace(Ts B Td:Mat)(hn:Ts.det≠0):
    (Ts⁻¹*horizontalScalar B Ts Td).trace=(Ts⁻¹*Td).trace:=by
  unfold horizontalScalar covPart matrixBracket
  rw [Matrix.mul_add,Matrix.trace_add,Matrix.mul_sub,Matrix.trace_sub]
  have L:=Matrix.nonsing_inv_mul Ts (isUnit_iff_ne_zero.mpr hn)
  have R:=Matrix.mul_nonsing_inv Ts (isUnit_iff_ne_zero.mpr hn)
  have C:(Ts⁻¹*(B*Ts)).trace=B.trace:=by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_comm (Ts⁻¹*B) Ts,
      ←Matrix.mul_assoc,R,one_mul]
  have E:(Ts⁻¹*(Ts*B)).trace=B.trace:=by
    rw [←Matrix.mul_assoc,L,one_mul]
  rw [C,E,sub_self,add_zero]

theorem horizontal_tracefree_from_det(Ts B Td:Mat)(hT:Ts.det=1)
    (d:HasDerivAt (fun t:ℝ=>(Ts+t•Td).det) 0 0):
    (Ts⁻¹*horizontalScalar B Ts Td).trace=0:=by
  rw [horizontal_scalar_trace Ts B Td (by rw [hT];norm_num)]
  have J:=AdS5CFT4.Gauge.IIBLinear.GL.determinant_general_jet Ts Td (by rw [hT];norm_num)
  rw [hT,one_mul] at J
  exact J.unique d
#print axioms actual_horizontal_delta_jet
#print axioms actual_horizontal_inverse_pair_jet
#print axioms actual_horizontal_fibre_jet
#print axioms horizontal_scalar_trace
#print axioms horizontal_tracefree_from_det
end AdS5CFT4.Gauge.KKNonAbelian
