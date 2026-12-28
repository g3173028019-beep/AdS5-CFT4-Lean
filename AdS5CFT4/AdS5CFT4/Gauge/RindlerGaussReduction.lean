import AdS5CFT4.Gauge.RindlerGaussFactor
/-! Cancellation of both endpoint indicial singularities in the
actual compact-coordinate KG row. The reduced Gauss parameters
depend on ν, Δ and the original boost frequency Ω=ωL. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Complex Real Set Polynomial
open scoped Polynomial
theorem first_gauss_coefficient(A B:ℂ){x:ℝ}(H:x∈Ioo (0:ℝ) 1):
    2*(x:ℂ)*(1-(x:ℂ))*logRate A B x+1=1+2*A-2*(A+B)*(x:ℂ):=by
  have X:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr H.1.ne'
  have Y:(1-(x:ℂ))≠0:=sub_ne_zero.mpr (by exact_mod_cast H.2.ne')
  unfold logRate
  field_simp [X,Y];ring
theorem second_gauss_coefficient(A B Ω:ℂ)(ν m2:ℝ){x:ℝ}(H:x∈Ioo (0:ℝ) 1)
    (F:A^2= -Ω^2/4)(G:B*(B-2)=(m2:ℂ)/4):
    (x:ℂ)*(1-(x:ℂ))*(logRate A B x^2+logRateD A B x)+logRate A B x+
      (Ω^2/(4*(x:ℂ))-((ν:ℂ)^2+1)/4-(m2:ℂ)/(4*(1-(x:ℂ))))=
        -((A+B-1/2)^2+(ν:ℂ)^2/4):=by
  have X:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr H.1.ne'
  have Y:(1-(x:ℂ))≠0:=sub_ne_zero.mpr (by exact_mod_cast H.2.ne')
  have U:Ω^2= -4*A^2:=by linear_combination 4*F
  have V:(m2:ℂ)=4*B*(B-2):=by linear_combination -4*G
  rw [U,V]
  unfold logRate logRateD
  field_simp [X,Y];ring
theorem genuine_gauss_reduction(P:ℂ[X])(A B Ω:ℂ)(ν m2:ℝ){x:ℝ}(H:x∈Ioo (0:ℝ) 1)
    (F:A^2= -Ω^2/4)(G:B*(B-2)=(m2:ℂ)/4):
    compactRow Ω ν m2 x (factored P A B x) (factoredD P A B x) (factoredDD P A B x)=
      powerFactor A B x*((x:ℂ)*(1-(x:ℂ))*P.derivative.derivative.eval (x:ℂ)+
      (1+2*A-2*(A+B)*(x:ℂ))*P.derivative.eval (x:ℂ)-
      ((A+B-1/2)^2+(ν:ℂ)^2/4)*P.eval (x:ℂ)):=by
  calc
    _=powerFactor A B x*((x:ℂ)*(1-(x:ℂ))*P.derivative.derivative.eval (x:ℂ)+
      (2*(x:ℂ)*(1-(x:ℂ))*logRate A B x+1)*P.derivative.eval (x:ℂ)+
      ((x:ℂ)*(1-(x:ℂ))*(logRate A B x^2+logRateD A B x)+logRate A B x+
        (Ω^2/(4*(x:ℂ))-((ν:ℂ)^2+1)/4-(m2:ℂ)/(4*(1-(x:ℂ)))))*P.eval (x:ℂ)):=by
          unfold compactRow factored factoredD factoredDD
          ring
    _=_:=by rw [first_gauss_coefficient A B H,second_gauss_coefficient A B Ω ν m2 H F G];ring
#print axioms genuine_gauss_reduction
end AdS5CFT4.Gauge.Rindler
