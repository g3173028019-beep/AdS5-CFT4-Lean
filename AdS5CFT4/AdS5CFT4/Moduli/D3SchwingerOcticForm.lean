import AdS5CFT4.Moduli.D3SchwingerQuartic

/-! The physical one-loop magnetic form factor has *no* quadratic
correction after F⁴. The next local term is t⁴/240 in this form,
i.e. a field-strength F⁸ operator. A finite degree-seven exponential
Taylor identity is enough; no formal exchange with the proper-time
integral is made here. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real Set Filter Asymptotics
open scoped Topology BigOperators

def ep (n:ℕ) (x:ℝ) := ∑ i ∈ Finset.range (n+1), x^i/(Nat.factorial i:ℝ)
def er (n:ℕ) (c t:ℝ) := (exp (c*t)-ep n (c*t))/t^n

theorem er_zero (n:ℕ) {c:ℝ} (hc:c≠0) :
    Tendsto (er n c) (𝓝 (0:ℝ)) (𝓝 0) := by
  have p := (Real.exp_sub_sum_range_succ_isLittleO_pow n).tendsto_div_nhds_zero
  have z : Tendsto (fun t:ℝ↦c*t) (𝓝 0) (𝓝 0) := (show Continuous (fun t:ℝ↦c*t) by fun_prop).tendsto' 0 0 (by simp)
  have q:=(p.comp z).const_mul (c^n)
  rw [mul_zero] at q
  apply q.congr; intro t; unfold er ep
  dsimp only [Function.comp_apply]; rw [mul_pow]
  by_cases h:t^n=0
  · simp [h]
  · field_simp

private theorem linear_taylor_cancel (t:ℝ) :
    2*(ep 7 (3*t)-3*ep 7 (2*t)+3*ep 7 t-1)-t^3*(ep 4 (2*t)+ep 4 t)=t^7/120 := by
  norm_num [ep,Finset.sum_range_succ,Nat.factorial]; ring

theorem unreduced_form {t:ℝ} (ht:t≠0) :
    form t=2*(exp t-1)^3/(t^3*exp t*(exp t+1)) := by
  have e := orbit_spin_factor t
  rw [finite_supertrace] at e
  have pos:=exp_pos t
  have nz : exp t-1≠0 := sub_ne_zero.mpr (by simpa using ht)
  have sp : exp t+1≠0 := by positivity
  have sh : sinh t=(exp t-1)*(exp t+1)/(2*exp t) := by
    rw [Real.sinh_eq,Real.exp_neg]; field_simp; ring
  have ch : cosh t-1=(exp t-1)^2/(2*exp t) := by
    rw [Real.cosh_eq,Real.exp_neg]; field_simp; ring
  calc
    _ = (t/sinh t)*(4*(cosh t-1)^2)/t^4 := by rw [e]; field_simp
    _ = _ := by rw [sh,ch]; field_simp [nz,sp] <;> ring

def octicQuot (t:ℝ) := if t=0 then 1/240 else (form t-1)/t^4

theorem proper_time_octic_value : ContinuousAt octicQuot 0 := by
  rw [continuousAt_iff_punctured_nhds]
  let E:=fun t:ℝ↦2*(er 7 3 t-3*er 7 2 t+3*er 7 1 t)-er 4 2 t-er 4 1 t+1/120
  have ce : Tendsto E (𝓝 (0:ℝ)) (𝓝 (1/120)) := by
    have A:=er_zero 7 (c:=3) (by norm_num)
    have B:=(er_zero 7 (c:=2) (by norm_num)).const_mul 3
    have C:=(er_zero 7 (c:=1) (by norm_num)).const_mul 3
    have D:=er_zero 4 (c:=2) (by norm_num)
    have E1:=er_zero 4 (c:=1) (by norm_num)
    have l:=((((A.sub B).add C).const_mul 2).sub D).sub E1
    simpa [E] using l.add_const (1/120:ℝ)
  have h : Tendsto (fun t:ℝ↦E t/(exp (2*t)+exp t)) (𝓝[≠] 0) (𝓝 (octicQuot 0)) := by
    have d : Continuous (fun t:ℝ↦exp (2*t)+exp t) := by fun_prop
    have li:=ce.div (d.tendsto 0) (by norm_num)
    norm_num [octicQuot,Pi.div_apply] at li ⊢; exact li.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have z:t≠0:=ht
  have r (n:ℕ) (c:ℝ) : t^n*er n c t=exp (c*t)-ep n (c*t) := by unfold er; field_simp
  have e2 : exp (2*t)=(exp t)^2 := by simpa using exp_natCast_mul 2 t
  have e3 : exp (3*t)=(exp t)^3 := by simpa using exp_natCast_mul 3 t
  have n : E t*t^7=2*(exp t-1)^3-t^3*(exp (2*t)+exp t) := by
    have a:=r 7 3; have b:=r 7 2; have c:=r 7 1; have d:=r 4 2; have e:=r 4 1
    rw [e3] at a; rw [e2] at b d ⊢; simp only [one_mul] at c e
    unfold E
    linear_combination (norm:=ring_nf) 2*a-6*b+6*c-t^3*d-t^3*e-(linear_taylor_cancel t)
  rw [octicQuot,if_neg z,unreduced_form z]
  have hp:=exp_pos t
  rw [e2] at n ⊢
  rw [show exp t^2+exp t = exp t*(exp t+1) by ring] at n ⊢
  have fpos : exp t+1≠0 := by positivity
  field_simp [fpos,z]
  linear_combination (norm:=ring_nf) n

#print axioms proper_time_octic_value
end AdS5CFT4.Moduli.Schwinger
