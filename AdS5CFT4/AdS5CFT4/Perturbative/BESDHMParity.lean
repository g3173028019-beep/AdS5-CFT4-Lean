import AdS5CFT4.Perturbative.BESAllBessel

/-! The angular cosine projections of the actual DHM unit-circle
gamma kernel, in the same Bessel normalization as BESAllBessel.
No Fourier parity selection rule is given as an axiom. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
open scoped Interval

def dhmC(n:ℕ)(x:ℝ):ℝ:=1/π*∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*cos (2*x*cos θ)
def dhmS(n:ℕ)(x:ℝ):ℝ:=1/π*∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*sin (2*x*cos θ)

theorem negOneParity(n:ℕ):(-1:ℝ)^n=if n%2=0 then 1 else -1:=by
  calc
    _=(-1:ℝ)^(2*(n/2)+n%2):=congrArg (fun k:ℕ=>(-1:ℝ)^k) (by omega)
    _=_:=by
      rw [pow_add,pow_mul];norm_num
      by_cases E:n%2=0
      · simp [E]
      · have F:n%2=1:=by omega
        simp [F]

theorem halfAngle(n:ℕ):
    cos ((n:ℝ)*π/2)=if n%2=0 then (-1:ℝ)^(n/2) else 0:=by
  have N:(n:ℝ)=2*((n/2:ℕ):ℝ)+((n%2:ℕ):ℝ):=by exact_mod_cast (show n=2*(n/2)+n%2 by omega)
  have H:(n:ℝ)*π/2=((n/2:ℕ):ℝ)*π+((n%2:ℕ):ℝ)*π/2:=by rw [N];ring
  rw [H,cos_add,cos_nat_mul_pi,sin_nat_mul_pi,zero_mul,sub_zero]
  by_cases E:n%2=0
  · simp [E]
  · have F:n%2=1:=by omega
    simp [F,cos_pi_div_two]

theorem halfAngleSin(n:ℕ):
    sin ((n:ℝ)*π/2)=if n%2=0 then 0 else (-1:ℝ)^(n/2):=by
  have N:(n:ℝ)=2*((n/2:ℕ):ℝ)+((n%2:ℕ):ℝ):=by exact_mod_cast (show n=2*(n/2)+n%2 by omega)
  have H:(n:ℝ)*π/2=((n/2:ℕ):ℝ)*π+((n%2:ℕ):ℝ)*π/2:=by rw [N];ring
  rw [H,sin_add,cos_nat_mul_pi,sin_nat_mul_pi,zero_mul,zero_add]
  by_cases E:n%2=0
  · simp [E]
  · have F:n%2=1:=by omega
    simp [F,sin_pi_div_two]

theorem c_reflect(n:ℕ)(x θ:ℝ):
    cos ((n:ℝ)*(π-θ))*cos (2*x*cos (π-θ))=
      (-1:ℝ)^n*(cos ((n:ℝ)*θ)*cos (2*x*cos θ)):=by
  rw [show (n:ℝ)*(π-θ)=(n:ℝ)*π-(n:ℝ)*θ by ring,
    cos_nat_mul_pi_sub,cos_pi_sub,show 2*x*(-cos θ)=-(2*x*cos θ) by ring,cos_neg]
  ring

theorem s_reflect(n:ℕ)(x θ:ℝ):
    cos ((n:ℝ)*(π-θ))*sin (2*x*cos (π-θ))=
      -((-1:ℝ)^n)*(cos ((n:ℝ)*θ)*sin (2*x*cos θ)):=by
  rw [show (n:ℝ)*(π-θ)=(n:ℝ)*π-(n:ℝ)*θ by ring,
    cos_nat_mul_pi_sub,cos_pi_sub,show 2*x*(-cos θ)=-(2*x*cos θ) by ring,sin_neg]
  ring

theorem cosine_wrong(n:ℕ)(x:ℝ)(N:n%2=1):dhmC n x=0:=by
  let f:ℝ→ℝ:=fun θ=>cos ((n:ℝ)*θ)*cos (2*x*cos θ)
  have A:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f π
  simp only [sub_self,sub_zero] at A
  have B:(fun θ=>f (π-θ))=fun θ=>-f θ:=by
    funext θ
    change cos ((n:ℝ)*(π-θ))*cos (2*x*cos (π-θ))=_
    rw [c_reflect,negOneParity];simp [N,f]
  rw [B,intervalIntegral.integral_neg] at A
  unfold dhmC
  change 1/π*(∫θ in (0:ℝ)..π,f θ)=0
  rw [show (∫θ in (0:ℝ)..π,f θ)=0 by linarith,mul_zero]

theorem sine_wrong(n:ℕ)(x:ℝ)(N:n%2=0):dhmS n x=0:=by
  let f:ℝ→ℝ:=fun θ=>cos ((n:ℝ)*θ)*sin (2*x*cos θ)
  have A:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f π
  simp only [sub_self,sub_zero] at A
  have B:(fun θ=>f (π-θ))=fun θ=>-f θ:=by
    funext θ
    change cos ((n:ℝ)*(π-θ))*sin (2*x*cos (π-θ))=_
    rw [s_reflect,negOneParity];simp [N,f]
  rw [B,intervalIntegral.integral_neg] at A
  unfold dhmS
  change 1/π*(∫θ in (0:ℝ)..π,f θ)=0
  rw [show (∫θ in (0:ℝ)..π,f θ)=0 by linarith,mul_zero]

theorem negOneSq(k:ℕ):(-1:ℝ)^k*(-1:ℝ)^k=1:=by rw [←mul_pow];norm_num

theorem physical_cos_mode(n:ℕ)(x:ℝ):
    dhmC n x=cos ((n:ℝ)*π/2)*allJ n x:=by
  rw [halfAngle]
  by_cases E:n%2=0
  · simp only [E,if_true,allJ,evenWave]
    unfold dhmC
    rw [show (-1:ℝ)^(n/2)*((-1:ℝ)^(n/2)/π*(∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*cos (2*x*cos θ)))=
        ((-1:ℝ)^(n/2)*(-1:ℝ)^(n/2))*(1/π*(∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*cos (2*x*cos θ))) by ring,
      negOneSq,one_mul]
  · simp [E,cosine_wrong n x (by omega)]

theorem physical_sin_mode(n:ℕ)(x:ℝ):
    dhmS n x=sin ((n:ℝ)*π/2)*allJ n x:=by
  rw [halfAngleSin]
  by_cases E:n%2=0
  · simp [E,sine_wrong n x E]
  · simp only [E,if_false,allJ,evenWave]
    unfold dhmS
    rw [show (-1:ℝ)^(n/2)*((-1:ℝ)^(n/2)/π*(∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*sin (2*x*cos θ)))=
        ((-1:ℝ)^(n/2)*(-1:ℝ)^(n/2))*(1/π*(∫θ in (0:ℝ)..π,cos ((n:ℝ)*θ)*sin (2*x*cos θ))) by ring,
      negOneSq,one_mul]

theorem physical_sine_wedge(n m:ℕ)(x:ℝ):
    dhmS n x*dhmC m x-dhmC n x*dhmS m x=
      sin (π*((n:ℝ)-m)/2)*allJ n x*allJ m x:=by
  rw [physical_sin_mode,physical_cos_mode,physical_cos_mode,physical_sin_mode,
    show π*((n:ℝ)-m)/2=(n:ℝ)*π/2-(m:ℝ)*π/2 by ring,sin_sub]
  ring

#print axioms physical_sine_wedge
end AdS5CFT4.Perturbative.BES
