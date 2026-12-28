import AdS5CFT4.Localization.MassQuartic
/-! # SU(2) massive one-box fixed-point sum
The chiral one-box Nekrasov formula is the physical input. Its two
individual residues have Cartan collision poles; only their sum extends.
No all-instanton partition or modular-completion identity is assumed. -/
open MeasureTheory Real Filter Set Finset
noncomputable section
namespace AdS5CFT4.Localization.InstantonResidue

def residue (m d : ℝ) : ℂ := (((d:ℂ)+Complex.I)^2-(m:ℂ)^2)/((d:ℂ)*((d:ℂ)+2*Complex.I))
def oneBox (m d : ℝ) : ℂ := -(m:ℂ)^2*(residue m d+residue m (-d))
def reg (m d : ℝ) := -m^2*(2-2*(1+m^2)/(d^2+4))
def hess (d : ℝ) := -4+4/(d^2+4)

theorem sum_residues (m d : ℝ) (hd : d≠0) : oneBox m d=(reg m d:ℂ) := by
  have A : (d:ℂ)≠0 := by exact_mod_cast hd
  have B : (d:ℂ)+2*Complex.I≠0 := by intro h;have H := congrArg Complex.im h;norm_num at H
  have C : -(d:ℂ)+2*Complex.I≠0 := by intro h;have H := congrArg Complex.im h;norm_num at H
  have D : (d:ℂ)^2+4≠0 := by exact_mod_cast (show d^2+4≠0 by positivity)
  have R : residue m d+residue m (-d)=2-2*(1+(m:ℂ)^2)/((d:ℂ)^2+4) := by
    unfold residue;push_cast only [Complex.ofReal_neg]
    rw [div_add_div _ _ (mul_ne_zero A B) (mul_ne_zero (neg_ne_zero.mpr A) C)]
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero A B) (mul_ne_zero (neg_ne_zero.mpr A) C))).2
    field_simp [D] <;> ring_nf <;> norm_num [Complex.I_sq,pow_succ] <;> ring
  unfold oneBox reg;rw [R];push_cast;ring

/-- The collision itself has zero squared Vandermonde; no integral needs
an assumption that a pole happens not to land on an eigenvalue. -/
theorem collision_safe (m d : ℝ) : (d:ℂ)^2*oneBox m d=(d:ℂ)^2*reg m d := by
  rcases eq_or_ne d 0 with h|h
  · simp [h]
  · rw [sum_residues m d h]

theorem mass_hessian (d : ℝ) : deriv (deriv (fun m ↦reg m d)) 0=hess d := by
  have P : (fun m ↦reg m d) = (fun m : ℝ ↦(-2+2/(d^2+4))*m^2+(2/(d^2+4))*m^4) := by funext m;unfold reg;ring
  have D (m : ℝ) := (((hasDerivAt_id' m).pow 2).const_mul (-2+2/(d^2+4))).add (((hasDerivAt_id' m).pow 4).const_mul (2/(d^2+4)))
  have E : deriv (fun m : ℝ ↦(-2+2/(d^2+4))*m^2+(2/(d^2+4))*m^4) =
      fun m ↦ 2*(-2+2/(d^2+4))*m+8/(d^2+4)*m^3 := by
    funext m;convert (D m).deriv using 1 <;> simp <;> ring
  rw [P,E];convert (((hasDerivAt_id' (0:ℝ)).const_mul (2*(-2+2/(d^2+4)))).add
    (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul (8/(d^2+4)))).deriv using 1 <;> simp [hess] <;> ring

def b (x : cartan 2) := (x 0-x 1)^2/16
@[fun_prop] theorem b_meas : Measurable b := by unfold b;fun_prop
@[simp] theorem b_nn (x : cartan 2) : 0≤b x := by unfold b;positivity

def avg (f : cartan 2→ℝ) := (∫ x,f x ∂weylMeasure 2)/partition 2

theorem int_bpow (j : ℕ) : Integrable (fun x ↦(b x)^j) (weylMeasure 2) := by
  convert (MassPairs.int_gap (N:=2) 0 1 (2*j)).div_const ((16:ℝ)^j) using 1
  funext x;unfold b;rw [div_pow,pow_mul]

theorem b_mean : avg b=3/8 := by
  have H := MassPairs.measured_pair_two (N:=2) (by decide)
  have eqn (x : cartan 2) : MassPairs.pair 2 x=32*b x := by
    simp [MassPairs.pair,Fin.sum_univ_two,b];ring
  unfold MassPairs.P at H;simp_rw [eqn] at H;rw [integral_const_mul] at H
  unfold avg;norm_num at H;linear_combination H/32

theorem b_square : avg (fun x ↦(b x)^2)=15/64 := by
  have H := MassQuartic.pair_four (N:=2) (by decide)
  have eqn (x : cartan 2) : MassPairs.pair 4 x=512*(b x)^2 := by
    simp [MassPairs.pair,Fin.sum_univ_two,b];ring
  unfold MassPairs.P at H;simp_rw [eqn] at H;rw [integral_const_mul] at H
  unfold avg;norm_num at H;linear_combination H/512

theorem scaled (x : cartan 2) {Y : ℝ} (h : 0<Y) :
    hess ((x 0-x 1)/(2*sqrt Y))=(-4+Y/(Y+b x)) := by
  unfold hess b;rw [div_pow,mul_pow,Real.sq_sqrt h.le]
  have D : (x 0-x 1)^2+16*Y≠0 := by positivity
  field_simp [h.ne',D] <;> ring
#print axioms collision_safe
#print axioms mass_hessian
#print axioms b_square
end AdS5CFT4.Localization.InstantonResidue
