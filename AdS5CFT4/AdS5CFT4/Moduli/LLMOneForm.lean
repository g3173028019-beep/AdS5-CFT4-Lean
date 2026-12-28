import AdS5CFT4.Moduli.LLMGreenKernel

/-! The point-source angular connection is fixed by the *same* half-BPS
datum z, with ε₁₂=+1. Its curl and height derivatives are derived from
the Cartesian kernels, preserving orientation of the circular plane. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real
def VX (u v y:ℝ):ℝ:= -v/(π*(den u v y)^2)
def VY (u v y:ℝ):ℝ:= u/(π*(den u v y)^2)
def dV(u v y a b c n m:ℝ):ℝ:=m/(π*(den u v y)^2)-2*n*dden u v y a b c/(π*(den u v y)^3)
theorem oneform_jet(u v y a b c t:ℝ)(hy:0<shift y c t):
    let U:=shift u a t
    let V:=shift v b t
    let Y:=shift y c t
    HasDerivAt (fun s↦VX (shift u a s) (shift v b s) (shift y c s)) (dV U V Y a b c (-V) (-b)) t ∧
    HasDerivAt (fun s↦VY (shift u a s) (shift v b s) (shift y c s)) (dV U V Y a b c U a) t :=by
  dsimp only
  have p:=den_pos (shift u a t) (shift v b t) hy
  have j:=((denJet u v y a b c t).fun_pow 2).const_mul π
  constructor
  · apply ((shiftJet v b t).neg.div j (by positivity)).congr_deriv;unfold dV;norm_num;field_simp <;> ring
  · apply ((shiftJet u a t).div j (by positivity)).congr_deriv;unfold dV;norm_num;field_simp <;> ring
/-- With z=1/2−K, the two mixed equations and the independent horizontal
curl equation hold in the bulk, before any circular specialization. -/
theorem curl_equations(u v:ℝ){y:ℝ}(hy:0<y):
    y*dV u v y 0 0 1 (-v) 0= -dK u v y 0 1 0 ∧
    y*dV u v y 0 0 1 u 0=dK u v y 1 0 0 ∧
    y*(dV u v y 1 0 0 u 1-dV u v y 0 1 0 (-v) (-1))= -dK u v y 0 0 1 :=by
  have e:den u v y≠0:=(den_pos u v hy).ne'
  unfold dV dK dden;constructor
  · field_simp;ring
  constructor
  · field_simp;ring
  · field_simp;unfold den;ring
#print axioms oneform_jet
#print axioms curl_equations
end AdS5CFT4.Moduli.LLM
