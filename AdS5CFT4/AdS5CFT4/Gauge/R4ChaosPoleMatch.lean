import AdS5CFT4.Gauge.R4ChaosShockGreen
/-! Independent horizon-pole-skipping first jet and shock-length
match. Input is the actual corrected horizon vv constraint at the
unperturbed chaos point of arXiv:1811.09641 (3.11),(3.13).
The paper does not print the off-point full E^(1)_vv; we don't
assume it. We compute the leading Einstein detuning and keep the
single higher-derivative horizon tensor coefficient as physical
input, separate from the independently computed shock equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Chaos
open Real
open Complex (I)
def omega(T w γ:ℝ):ℂ:=I*(2*π*T*(1+w*γ):ℝ)
def momentum(T k γ:ℝ):ℂ:=I*(sqrt 6*π*T*(1+k*γ):ℝ)
def horizonVV(T w k γ:ℝ)(a b c:ℂ):ℂ:=
    (-(3:ℂ)*I*(π*T:ℝ)*omega T w γ+(momentum T k γ)^2)*a
      -I*((2*π*T:ℝ)+I*omega T w γ)*(omega T w γ*b+2*momentum T k γ*c)
    -γ*(138*π^2*T^2:ℝ)*a
def rowJet(T w k:ℝ)(a b c:ℂ):ℂ:=
    (2*π^2*T^2:ℝ)*((3*(w-2*k-23):ℝ)*a-((2*w):ℝ)*(b+(sqrt 6:ℝ)*c))
def quadraticVV(T w k:ℝ)(a b c:ℂ):ℂ:=
    -(6*π^2*T^2*k^2:ℝ)*a-(4*π^2*T^2*w^2:ℝ)*b-
       (4*sqrt 6*π^2*T^2*w*k:ℝ)*c
theorem actual_row_expansion(T w k γ:ℝ)(a b c:ℂ):
    horizonVV T w k γ a b c=(γ:ℂ)*rowJet T w k a b c+
       (γ:ℂ)^2*quadraticVV T w k a b c:=by
  have S:((sqrt (6:ℝ):ℝ):ℂ)^2=6:=by exact_mod_cast sq_sqrt (by norm_num:0≤(6:ℝ))
  unfold horizonVV omega momentum rowJet quadraticVV
  push_cast
  ring_nf
  have I4:I^4=1:=by rw [show I^4=(I^2)^2 by ring,Complex.I_sq];norm_num
  rw [Complex.I_sq,I4]
  rw [S]
  ring

theorem actual_constraint_jet (T w k:ℝ)(a b c:ℂ):
    horizonVV T w k 0 a b c=0 ∧
    HasDerivAt (fun γ=>horizonVV T w k γ a b c) (rowJet T w k a b c) 0:=by
  refine ⟨by rw [actual_row_expansion];simp,?_⟩
  have G:HasDerivAt (fun γ:ℝ=>(γ:ℂ)) 1 0:=(hasDerivAt_id' (0:ℝ)).ofReal_comp
  have J:=(G.mul_const (rowJet T w k a b c)).add ((G.pow 2).mul_const (quadraticVV T w k a b c))
  convert J using 1
  · funext γ;exact actual_row_expansion T w k γ a b c
  · simp
theorem unique_detuning {T:ℝ}(hT:0<T)(w k:ℝ):
    (∀a b c:ℂ,deriv (fun γ=>horizonVV T w k γ a b c) 0=0) ↔
    w=0∧k= -(23/2):=by
  have E:∀a b c:ℂ,deriv (fun γ=>horizonVV T w k γ a b c) 0=rowJet T w k a b c:=
      fun a b c=>(actual_constraint_jet T w k a b c).2.deriv
  simp_rw [E]
  constructor
  · intro H
    have U:=H 0 1 0
    have V:=H 1 0 0
    have p:0<2*π^2*T^2:=by positivity
    have pZ:((2*π^2*T^2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr p.ne'
    unfold rowJet at U V
    simp [hT.ne'] at U V
    have W:w=0:=by exact_mod_cast U
    rw [W] at V
    have R:=congrArg Complex.re V
    simp [Complex.mul_re,Complex.sub_re] at R
    refine ⟨W,by linarith⟩
  · rintro ⟨rfl,rfl⟩ a b c
    unfold rowJet;norm_num

/-- Exact fixed-T radius in the supplied smooth representative of
the five-dimensional metric, near γ=0. Its first γ jet is physical. -/
def radiusAtT(T γ:ℝ):ℝ:=π*T*(1-120*γ)/(1-105*γ)
theorem actual_fixed_temperature {T γ:ℝ}(hT:0<T)(h1:0<1-120*γ)(h2:0<1-105*γ):
    temperature (radiusAtT T γ) γ=T:=by
  have p:0<radiusAtT T γ:=by unfold radiusAtT;positivity
  rw [actual_temp p h1.ne',radiusAtT]
  have h2':1-γ*105≠0:=by linarith
  have h1':1-γ*120≠0:=by linarith
  field_simp [pi_ne_zero,h1.ne',h2.ne',h1',h2'] <;>ring

theorem fixed_radius_jet(T:ℝ):
    radiusAtT T 0=π*T∧HasDerivAt (radiusAtT T) (-15*π*T) 0:=by
  constructor
  · norm_num [radiusAtT]
  · have A:=((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id' (0:ℝ)).const_mul 120))
    have B:=((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id' (0:ℝ)).const_mul 105))
    have J:=((A.const_mul (π*T)).div B (by norm_num))
    convert J using 1
    · rfl
    · norm_num;ring

def massAtT(T γ:ℝ):ℝ:=mass (radiusAtT T γ) γ
theorem actual_fixed_mass_jet(T:ℝ):
    massAtT T 0=sqrt 6*π*T ∧
    HasDerivAt (massAtT T) (-(23/2)*(sqrt 6*π*T)) 0:=by
  have R:=fixed_radius_jet T
  have S:HasDerivAt (fun γ:ℝ=>1+7*γ) 7 0:=by
    convert ((hasDerivAt_id' (0:ℝ)).const_mul 7).const_add 1 using 1 <;>ring
  have J:=(R.2.const_mul (sqrt (6:ℝ))).fun_mul (S.sqrt (by norm_num))
  constructor
  · unfold massAtT mass m0;rw [R.1];norm_num;ring
  · convert J using 1
    · rfl
    · rw [R.1];norm_num;ring

def velocity (T γ:ℝ):ℝ:=2*π*T/massAtT T γ
theorem physical_velocity_jet {T:ℝ}(hT:0<T):
    velocity T 0=2/sqrt 6 ∧
    HasDerivAt (velocity T) ((23/2)*(2/sqrt 6)) 0:=by
  have M:=actual_fixed_mass_jet T
  have P:0<sqrt (6:ℝ)*π*T:=by positivity
  refine ⟨?_,?_⟩
  · unfold velocity;rw [M.1];field_simp [P.ne',hT.ne',pi_ne_zero,show sqrt (6:ℝ)≠0 by positivity]
  · have J:=(hasDerivAt_const (0:ℝ) (2*π*T)).div M.2 (by rw [M.1];exact P.ne')
    convert J using 1
    · rfl
    · rw [M.1];field_simp [P.ne',hT.ne',pi_ne_zero,show sqrt (6:ℝ)≠0 by positivity];ring

theorem physical_star_match {T:ℝ}(hT:0<T):
    HasDerivAt (fun γ=>omega T 0 γ) 0 0 ∧
    HasDerivAt (fun γ=>momentum T (-(23/2)) γ)
      (I*((-(23/2)*(sqrt 6*π*T):ℝ):ℂ)) 0 ∧
    HasDerivAt (fun γ=>I*(massAtT T γ:ℂ))
      (I*((-(23/2)*(sqrt 6*π*T):ℝ):ℂ)) 0:=by
  refine ⟨?_,?_,((actual_fixed_mass_jet T).2.ofReal_comp).const_mul I⟩
  · convert hasDerivAt_const (0:ℝ) (I*(2*π*T:ℝ)) using 1
    funext γ;unfold omega;simp
  · have J:=(((hasDerivAt_id' (0:ℝ)).const_mul (-(23/2))).const_add 1).const_mul (sqrt 6*π*T)
    convert J.ofReal_comp.const_mul I using 1
    · rfl
    · norm_num;ring
#print axioms actual_constraint_jet
#print axioms unique_detuning
#print axioms actual_fixed_mass_jet
#print axioms physical_velocity_jet
#print axioms physical_star_match
end AdS5CFT4.Gauge.R4Chaos
