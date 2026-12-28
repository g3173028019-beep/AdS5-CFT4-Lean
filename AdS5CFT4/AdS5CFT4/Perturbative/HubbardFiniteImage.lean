import AdS5CFT4.Perturbative.HubbardBoundNorm

/-! Finite-ring localized relative wave with quarter-turn
twist η=i (η=−i is its conjugate). This is the selected
physical twist after removing common flux and factoring the
Bloch phase of the center of mass. Do not use the periodic
η=1 finite-volume model in its place: it gives different
leading exponential corrections. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hubbard
open Complex

theorem phase_neg_pi:phase (-Real.pi)=(-1:ℂ):=by
  unfold phase;rw [Complex.exp_mul_I]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,
    Real.cos_pi,Real.sin_pi]
  simp

theorem phase_neg_half_pi:phase (-(Real.pi/2))= -I:=by
  unfold phase;rw [Complex.exp_mul_I]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp

theorem phase_neg_intpi(n:ℕ):phase (-((n:ℝ)*Real.pi))=(-1:ℂ)^n:=by
  induction n with
  | zero=>simp [phase]
  | succ n ih=>
    rw [show -(((n+1:ℕ):ℝ)*Real.pi)=-((n:ℝ)*Real.pi)+(-Real.pi) by push_cast;ring]
    rw [phase_add,ih,phase_neg_pi,pow_succ]

/-- The RSS source twist φ=π(L+1)/(2L), physical Bloch
p=2πn/L, and removal of the common particle/hole flux give
this exact relative boundary factor. Its sign is the only
mode-parity dependence; both are quarter turns. -/
theorem selected_relative_twist(L n:ℕ)(H:0<L):
    phase (-(Real.pi*((L:ℝ)+1)/(2*(L:ℝ))*(L:ℝ)+
      (2*Real.pi*(n:ℝ)/(L:ℝ)+Real.pi)*(L:ℝ)/2))=
      (-1:ℂ)^(L+n)*(-I):=by
  have E: (L:ℝ)≠0:=by exact_mod_cast H.ne'
  have C:Real.pi*((L:ℝ)+1)/(2*(L:ℝ))*(L:ℝ)+
      (2*Real.pi*(n:ℝ)/(L:ℝ)+Real.pi)*(L:ℝ)/2=
      ((L+n:ℕ):ℝ)*Real.pi+Real.pi/2:=by
    push_cast;field_simp [E] <;>ring
  rw [C,neg_add,phase_add,phase_neg_intpi,phase_neg_half_pi]

def winding (r:ℝ)(L:ℕ):ℂ:=(r:ℂ)^L
def image (r:ℝ)(L j:ℕ):ℂ:=
  ((r:ℂ)^j - (r:ℂ)^(L-j)*winding r L+
    I*((r:ℂ)^(L-j)-(r:ℂ)^j*winding r L))/(1+winding r L^2)

theorem image_den_ne(r:ℝ)(L:ℕ):1+winding r L^2≠0:=by
  unfold winding
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_add]
  exact_mod_cast (show (1+(r^L)^2:ℝ)≠0 by positivity)

theorem contact_image(r:ℝ)(L:ℕ):
    image r L 0=(1-winding r L^2)/(1+winding r L^2):=by
  unfold image
  simp only [pow_zero,Nat.sub_zero,one_mul,winding,sub_self,mul_zero,add_zero,pow_two]

theorem boundary_image(r:ℝ)(L:ℕ):image r L L=I*image r L 0:=by
  rw [contact_image];unfold image
  simp only [Nat.sub_self,pow_zero,one_mul,winding,sub_self,zero_add,pow_two]
  field_simp [image_den_ne r L] <;>ring

theorem interior_image(r:ℝ)(L j:ℕ)(R:0<r)(J:0<j)(K:j<L):
    (r:ℂ)*(image r L (j+1)+image r L (j-1))=
      ((r:ℂ)^2+1)*image r L j:=by
  have A:L-(j+1)+1=L-j:=by omega
  have B:L-(j-1)=L-j+1:=by omega
  have C:j-1+1=j:=by omega
  have P:(r:ℂ)^(L-j)=(r:ℂ)^(L-(j+1))*(r:ℂ):=by rw [←pow_succ,A]
  have Q:(r:ℂ)^j=(r:ℂ)^(j-1)*(r:ℂ):=by rw [←pow_succ,C]
  unfold image
  simp only [B,pow_succ]
  rw [P,Q]
  field_simp [image_den_ne r L] <;>ring

/-- Exact selected contact readout eliminating the two
neighbors of the coincident site using the quarter-turn
boundary. The only winding term is r^(2L). -/
theorem boundary_neighbors(r:ℝ)(L:ℕ)(R:0<r)(H:1≤L):
    image r L 1-I*image r L (L-1)=
      ((r:ℂ)+(r:ℂ)⁻¹)*image r L 0+(r:ℂ)-(r:ℂ)⁻¹:=by
  rw [contact_image];unfold image
  have C:L-(L-1)=1:=by omega
  rw [C,pow_one]
  have T:L-1+1=L:=by omega
  have W:winding r L=(r:ℂ)^(L-1)*(r:ℂ):=by unfold winding;rw [←pow_succ,T]
  have D:=image_den_ne r L
  rw [W] at D ⊢
  generalize ((r:ℂ)^(L-1))=a at D ⊢
  have RN:(r:ℂ)≠0:=by exact_mod_cast R.ne'
  have D':1+a^2*(r:ℂ)^2≠0:=by convert D using 1;ring
  field_simp [RN,D,D',mul_pow]
  ring_nf
  simp [Complex.I_sq]
  have D'' : 1+(r:ℂ)^2*a^2≠0:=by simpa only [mul_comm ((r:ℂ)^2) (a^2)] using D'
  field_simp [D''] <;>ring

def ringEnergy(b U r:ℝ):ℝ:=b*(r+r⁻¹)-U

theorem finite_contact_iff(b U r:ℝ)(L:ℕ)(R:0<r)(H:1≤L):
    (b:ℂ)*(image r L 1-I*image r L (L-1))=(ringEnergy b U r:ℂ)*image r L 0 ↔
      (U:ℂ)*(1-winding r L^2)/(1+winding r L^2)=(b:ℂ)*((r:ℂ)⁻¹-r):=by
  rw [boundary_neighbors r L R H,contact_image]
  unfold ringEnergy
  push_cast
  constructor <;> intro E <;>linear_combination E

/-- Exact residual at the infinite-line binding ratio.
No finite-volume solution is assumed for small L. -/
theorem physical_winding_residual {b U:ℝ}(B:0<b)(V:0<U)(L:ℕ):
    U*(1-(rho b U)^(2*L))/(1+(rho b U)^(2*L))-U =
      -2*U*(rho b U)^(2*L)/(1+(rho b U)^(2*L)):=by
  field_simp [show 1+(rho b U)^(2*L)≠0 by
    rw [mul_comm,pow_mul];positivity] <;>ring

theorem physical_winding_abs {b U:ℝ}(B:0<b)(V:0<U)(L:ℕ):
    |U*(1-(rho b U)^(2*L))/(1+(rho b U)^(2*L))-U|≤
      2*U*(rho b U)^(2*L):=by
  rw [physical_winding_residual B V]
  have R:0≤rho b U:= (rho_interval B V).1.le
  rw [abs_div,abs_of_pos (by positivity : 0<1+(rho b U)^(2*L)),
    show |(-2*U*(rho b U)^(2*L))|=2*U*(rho b U)^(2*L) by
      rw [show -2*U*(rho b U)^(2*L)= -(2*U*(rho b U)^(2*L)) by ring,abs_neg,abs_of_nonneg (by positivity)]]
  exact div_le_self (by positivity) (by linarith [pow_nonneg R (2*L)])

#print axioms interior_image
#print axioms finite_contact_iff
#print axioms physical_winding_abs
end AdS5CFT4.Perturbative.Hubbard
