import AdS5CFT4.Moduli.GlobalHKLLKernel
import AdS5CFT4.Protected.GlobalCylinderEndpoint
/-! Actual Δ=4 massless global AdS5 s-wave normal modes, normalized
at the center; the boundary coefficient is independently derived
by the actual Jacobi ODE/endpoint theorem. The compact log-cos time
kernel recovers the true center field for every finite real packet
of these positive/negative frequency normal modes. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.HKLL
open Real Filter Set Finset Polynomial
open scoped BigOperators Topology

def boundaryAmp(n:ℕ):ℝ:=(poly 4 0 n).eval 1
def timeMode(n:ℕ)(a b t:ℝ):ℝ:=a*cos (omega 4 0 n*t)+b*sin (omega 4 0 n*t)
def bulkMode(n:ℕ)(a b t x:ℝ):ℝ:=mode 4 0 n x*timeMode n a b t
def boundaryTrace(n:ℕ)(a b t:ℝ):ℝ:=boundaryAmp n*timeMode n a b t
def centerTrace(n:ℕ)(a b t:ℝ):ℝ:=bulkMode n a b t 0

theorem center_mode_value(n:ℕ):mode 4 0 n 0=1:=by
  simp [mode,AdS4CFT3.GlobalSpectrum.prefactor,←Polynomial.coeff_zero_eq_eval_zero,normalized_mode]

theorem true_boundary_amplitude(n:ℕ):
    boundaryAmp n=(-1:ℝ)^n*((n:ℝ)+2)/2:=by
  unfold boundaryAmp
  rw [AdS5CFT4.Protected.GlobalCylinder.endpoint_formula (by norm_num:2≤(4:ℝ))]
  simp only [Nat.cast_zero,add_zero,zero_add]
  have G2:Gamma 2=1:=by simpa using Gamma_nat_eq_factorial 1
  have G3:Gamma 3=2:=by simpa using Gamma_nat_eq_factorial 2
  have np:0<(n:ℝ)+2:=by positivity
  rw [show (n:ℝ)+4-1=(n+2)+1 by ring,Gamma_add_one np.ne',show (4:ℝ)-1=3 by norm_num,G2,G3]
  field_simp [(Gamma_pos_of_pos np).ne'] <;>ring

theorem actual_massless_KG {L x:ℝ}(Lp:0<L)(xp:0<x)(xh:x<1)(n:ℕ):
    separatedKG L 4 (omega 4 0 n) 0 (mode 4 0 n) x=0:=
  physical_normal_modes Lp xp xh 4 0 n

theorem actual_boundary_trace (n:ℕ)(a b t:ℝ):
    Tendsto (fun x=>bulkMode n a b t x/(1-x)^((4:ℝ)/2)) (𝓝[<]1)
      (𝓝 (boundaryTrace n a b t)):=by
  have C:=(regular_UV 4 0 n).mul_const (timeMode n a b t)
  apply C.congr'
  filter_upwards with x
  unfold bulkMode
  ring

theorem amplitude_kernel_product(n:ℕ):
    (-4/Real.pi)*boundaryAmp n*cosLogIntegral (n+2)=1:=by
  have P:=logCos_fourier (n+1)
  push_cast at P
  change cosLogIntegral (n+2)=(-1:ℝ)^(n+1)*Real.pi/(2*((n:ℝ)+1+1)) at P
  rw [P,true_boundary_amplitude]
  have np:0<(n:ℝ)+2:=by positivity
  have sign:(-1:ℝ)^n*(-1:ℝ)^(n+1)= -1:=by
    have Q:((-1:ℝ)^n)^2=1:=by
      rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    rw [pow_succ,←mul_assoc,←pow_two,Q,one_mul]
  calc
    _= -((-1:ℝ)^n*(-1:ℝ)^(n+1)):=by
      field_simp [Real.pi_ne_zero,np.ne',show (n:ℝ)+1+1≠0 by positivity] <;>ring
    _=1:=by rw [sign];ring

theorem omega_massless(n:ℕ):omega 4 0 n=2*(n+2:ℕ):=by unfold omega;push_cast;ring

theorem actual_smear_single(n:ℕ)(a b t:ℝ):
    smear (boundaryTrace n a b) t=centerTrace n a b t:=by
  unfold boundaryTrace centerTrace bulkMode timeMode
  rw [center_mode_value,one_mul,omega_massless]
  push_cast
  have E:(fun u=>boundaryAmp n*(a*cos (2*((n:ℝ)+2)*u)+b*sin (2*((n:ℝ)+2)*u)))=
    (fun u=>(boundaryAmp n*a)*cos (2*((n:ℝ)+2)*u)+(boundaryAmp n*b)*sin (2*((n:ℝ)+2)*u)):=by
    funext u;ring
  rw [E,smear_add (by fun_prop) (by fun_prop)]
  have w:((n:ℝ)+2)=((n+2:ℕ):ℝ):=by push_cast <;>rfl
  rw [w,translatedCos,translatedSin]
  have J:=amplitude_kernel_product n
  calc
    _=((-4/Real.pi)*boundaryAmp n*cosLogIntegral (n+2))*
      (a*cos (2*((n+2:ℕ):ℝ)*t)+b*sin (2*((n+2:ℕ):ℝ)*t)):=by ring
    _=_:=by rw [J,one_mul]

def finiteBoundary (A B:ℕ→ℝ)(s:Finset ℕ)(t:ℝ):ℝ:=∑n∈s,boundaryTrace n (A n) (B n) t
def finiteCenter (A B:ℕ→ℝ)(s:Finset ℕ)(t:ℝ):ℝ:=∑n∈s,centerTrace n (A n) (B n) t

theorem actual_finite_HKLL(A B:ℕ→ℝ)(s:Finset ℕ)(t:ℝ):
    smear (finiteBoundary A B s) t=finiteCenter A B s t:=by
  unfold finiteBoundary finiteCenter
  rw [smear_finite_sum _ _ (fun n _=>by unfold boundaryTrace timeMode;fun_prop)]
  exact sum_congr rfl (fun n _=>actual_smear_single n _ _ t)

#print axioms true_boundary_amplitude
#print axioms amplitude_kernel_product
#print axioms actual_massless_KG
#print axioms actual_boundary_trace
#print axioms actual_smear_single
#print axioms actual_finite_HKLL
end AdS5CFT4.Moduli.GlobalKG.HKLL
