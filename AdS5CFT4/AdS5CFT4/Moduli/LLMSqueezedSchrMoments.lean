import AdS5CFT4.Moduli.LLMSqueezedSchrWave
/-! Genuine coordinate and derivative norms from the Schrödinger
oscillator wave functions. Normalizations are for [q,p]=i with
q=x/√2, p=−i√2∂x; not guessed from the classical droplet moments. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Squeezed
open MeasureTheory Real

theorem linear_pair_norm {i j:ℕ}(ij:i≠j)(a b:ℝ):
    (∫x:ℝ,(a*wave i x+b*wave j x)^2)=a^2+b^2:=by
  have E:(fun x:ℝ=>(a*wave i x+b*wave j x)^2)=
      fun x=>a^2*(wave i x*wave i x)+2*a*b*(wave i x*wave j x)+b^2*(wave j x*wave j x):=by
    funext x;ring
  have h₁:Integrable (fun x:ℝ=>a^2*(wave i x*wave i x)) volume:=(wave_pair_int i i).const_mul _
  have h₂:Integrable (fun x:ℝ=>2*a*b*(wave i x*wave j x)) volume:=(wave_pair_int i j).const_mul _
  have h₃:Integrable (fun x:ℝ=>b^2*(wave j x*wave j x)) volume:=(wave_pair_int j j).const_mul _
  have h₁₂:Integrable (fun x:ℝ=>a^2*(wave i x*wave i x)+2*a*b*(wave i x*wave j x)) volume:=h₁.add h₂
  rw [E,integral_add h₁₂ h₃,integral_add h₁ h₂]
  simp [integral_const_mul,wave_gram,ij]

theorem position_moment(n:ℕ):(∫x:ℝ,(x*wave n x)^2)=2*n+1:=by
  have E:(fun x:ℝ=>(x*wave n x)^2)=
      fun x=>(sqrt ((n:ℝ)+1)*wave (n+1) x+sqrt (n:ℝ)*wave (n-1) x)^2:=by
    funext x;rw [wave_position_ladder]
  rw [E,linear_pair_norm (by omega:n+1≠n-1),
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  ring

theorem derivative_moment(n:ℕ):(∫x:ℝ,(dwave n x)^2)=((2*n+1:ℝ))/4:=by
  have E:(fun x:ℝ=>(dwave n x)^2)=fun x=>
      ((-sqrt ((n:ℝ)+1)/2)*wave (n+1) x+(sqrt (n:ℝ)/2)*wave (n-1) x)^2:=by
    funext x;unfold dwave;ring
  rw [E,linear_pair_norm (by omega:n+1≠n-1),div_pow,div_pow,neg_sq,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  ring

def qMoment(n:ℕ):ℝ:=(∫x:ℝ,(x*wave n x)^2)/2
def pMoment(n:ℕ):ℝ:=2*(∫x:ℝ,(deriv (wave n) x)^2)

theorem oscillator_moments(n:ℕ):qMoment n=(n:ℝ)+1/2 ∧ pMoment n=(n:ℝ)+1/2:=by
  unfold qMoment pMoment
  simp_rw [(wave_jet n _).deriv]
  rw [position_moment,derivative_moment]
  constructor <;>ring

#print axioms position_moment
#print axioms derivative_moment
#print axioms oscillator_moments
end AdS5CFT4.Moduli.LLM.Squeezed
