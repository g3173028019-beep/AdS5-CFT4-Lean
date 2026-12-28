import AdS5CFT4.Perturbative.QSCSmallSpinMu13Shift

/-! Actual finite-g exterior Zhukovsky inverse with a harmonic
subtraction. This gives a genuine upper-half-plane shift inverse
for a source starting at order 1/u; its series is absolutely
summable even though the unrenormalized source series is not. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Filter Finset
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def invX(g:ℝ)(u:ℂ):ℂ:=(exterior g u)⁻¹
def raised(u:ℂ)(n:ℕ):ℂ:=u+(n:ℂ)*I

theorem raised_im(u:ℂ)(n:ℕ):(raised u n).im=u.im+n:=by simp [raised,Complex.add_im,Complex.mul_im]

theorem raised_add(u:ℂ)(n:ℕ):raised (u+I) n=raised u (n+1):=by
  unfold raised;push_cast;ring

theorem raised_pos(u:ℂ)(U:1≤u.im)(n:ℕ):0<(raised u n).im:=by
  rw [raised_im];positivity [lt_of_lt_of_le zero_lt_one U]

theorem raised_ge(u:ℂ)(U:1≤u.im)(n:ℕ):(n:ℝ)+1≤‖raised u n‖:=by
  calc
    _≤(raised u n).im:=by rw [raised_im];linarith
    _≤_:=Complex.im_le_norm _

theorem invX_le_one(g:ℝ)(G:0<g)(u:ℂ)(U:0<u.im):‖invX g u‖≤1:=by
  unfold invX
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (exterior_spec g u G U).1.le

theorem invX_raised_bound(g:ℝ)(G:0<g)(u:ℂ)(U:1≤u.im)(n:ℕ):
    ‖invX g (raised u n)‖≤2*g/((n:ℝ)+1):=by
  have H:=exterior_inv_bound g (raised u n) G (raised_pos u U n)
  exact H.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by rw [raised_im];linarith))

theorem invX_rational_residual(g:ℝ)(G:0<g)(u:ℂ)(U:0<u.im):
    invX g u-(g:ℂ)/u=((g:ℂ)/u)*(invX g u)^2:=by
  obtain ⟨X,V⟩:=exterior_spec g u G U
  have X0:exterior g u≠0:=norm_pos_iff.mp (by linarith)
  have U0:u≠0:=by intro E;rw [E,Complex.zero_im] at U;linarith
  let z:=exterior g u
  have H:u*z⁻¹=(g:ℂ)*(1+(z⁻¹)^2):=by
    have W:(g:ℂ)*(z+z⁻¹)=u:=V
    rw [←W]
    field_simp [show z≠0 from X0]
  change z⁻¹-(g:ℂ)/u=((g:ℂ)/u)*(z⁻¹)^2
  apply (mul_left_cancel₀ U0)
  rw [mul_sub,show u*((g:ℂ)/u)=(g:ℂ) by field_simp [U0],
      ←mul_assoc,show u*((g:ℂ)/u)=(g:ℂ) by field_simp [U0],H]
  ring

def harmonicTerm(g:ℝ)(u:ℂ)(n:ℕ):ℂ:=
  invX g (raised u n)-(g:ℂ)/(((n:ℂ)+1)*I)

theorem harmonic_term_bound(g:ℝ)(G:0<g)(u:ℂ)(U:1≤u.im)(n:ℕ):
    ‖harmonicTerm g u n‖≤(2*g^2+g*‖I-u‖)/((n:ℝ)+1)^2:=by
  let v:=raised u n
  let a:ℂ:=((n:ℂ)+1)*I
  have V:0<v.im:=raised_pos u U n
  have B:((n:ℝ)+1)≤‖v‖:=raised_ge u U n
  have V0:v≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0<(n:ℝ)+1) B)
  have A:‖a‖=(n:ℝ)+1:=by
    unfold a;rw [norm_mul,norm_I,mul_one,show (n:ℂ)+1=((n:ℝ)+1:ℝ) by push_cast;rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have A0:a≠0:=norm_pos_iff.mp (by rw [A];positivity)
  have E:(g:ℂ)/v-(g:ℂ)/a=(g:ℂ)*(I-u)/(v*a):=by
    field_simp [V0,A0]
    unfold v a raised
    ring
  have K:‖(g:ℂ)/v‖≤g/((n:ℝ)+1):=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G]
    exact div_le_div_of_nonneg_left G.le (by positivity) B
  have W:=invX_raised_bound g G u U n
  have W1:=invX_le_one g G v V
  have W2:‖invX g v‖^2≤2*g/((n:ℝ)+1):=
    (by nlinarith [norm_nonneg (invX g v)] : ‖invX g v‖^2≤‖invX g v‖).trans W
  unfold harmonicTerm
  change ‖invX g v-(g:ℂ)/a‖≤_
  rw [show invX g v-(g:ℂ)/a=(invX g v-(g:ℂ)/v)+((g:ℂ)/v-(g:ℂ)/a) by ring,
    invX_rational_residual g G v V,E]
  calc
    _≤‖(g:ℂ)/v*(invX g v)^2‖+‖(g:ℂ)*(I-u)/(v*a)‖:=norm_add_le _ _
    _=‖(g:ℂ)/v‖*‖invX g v‖^2+g*‖I-u‖/(‖v‖*((n:ℝ)+1)):=by
      simp only [norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G,A]
    _≤(g/((n:ℝ)+1))*(2*g/((n:ℝ)+1))+
          g*‖I-u‖/(((n:ℝ)+1)*((n:ℝ)+1)):=by
      gcongr
    _=_:=by field_simp [show (n:ℝ)+1≠0 by positivity]

theorem harmonic_summable(g:ℝ)(G:0<g)(u:ℂ)(U:1≤u.im):
    Summable (fun n=>‖harmonicTerm g u n‖):=by
  have A:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  have B:Summable (fun n:ℕ=>(2*g^2+g*‖I-u‖)/((n:ℝ)+1)^2):=by
    simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using
      (((summable_nat_add_iff 1).2 A).mul_left (2*g^2+g*‖I-u‖))
  exact B.of_nonneg_of_le (fun _=>norm_nonneg _) (harmonic_term_bound g G u U)

def harmonicInverse(g:ℝ)(u:ℂ):ℂ:= -(∑'n,harmonicTerm g u n)

theorem invX_raised_tendsto(g:ℝ)(G:0<g)(u:ℂ)(U:1≤u.im):
    Tendsto (fun n:ℕ=>invX g (raised u n)) atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ=>2*g/((n:ℝ)+1)) atTop (𝓝 0):=by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  exact squeeze_zero_norm (invX_raised_bound g G u U) H

theorem harmonic_inverse_shift(g:ℝ)(G:0<g)(u:ℂ)(U:1≤u.im):
    harmonicInverse g (u+I)-harmonicInverse g u=invX g u:=by
  have U':1≤(u+I).im:=by simp [Complex.add_im];linarith
  have A:=((harmonic_summable g G u U).of_norm.hasSum.tendsto_sum_nat).sub
    ((harmonic_summable g G (u+I) U').of_norm.hasSum.tendsto_sum_nat)
  have B:Tendsto (fun n:ℕ=>invX g u-invX g (raised u n)) atTop (𝓝 (invX g u)):=by
    simpa using (invX_raised_tendsto g G u U).const_sub (invX g u)
  have E:∀N:ℕ,(∑ n∈range N,harmonicTerm g u n)-(∑ n∈range N,harmonicTerm g (u+I) n)=
      invX g u-invX g (raised u N):=by
    intro N
    rw [←sum_sub_distrib]
    calc
      _=∑n∈range N,(invX g (raised u n)-invX g (raised u (n+1))):=by
        apply sum_congr rfl
        intro n _
        unfold harmonicTerm
        rw [raised_add]
        ring
      _=_:=by rw [sum_range_sub'];simp [raised]
  have F:=tendsto_nhds_unique (A.congr E) B
  unfold harmonicInverse
  linear_combination F

#print axioms harmonic_summable
#print axioms harmonic_inverse_shift
end AdS5CFT4.Perturbative.QSC.SmallSpin
