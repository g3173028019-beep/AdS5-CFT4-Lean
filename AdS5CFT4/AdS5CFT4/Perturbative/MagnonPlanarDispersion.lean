import AdS5CFT4.Perturbative.MagnonCentralCharacter
import AdS5CFT4.Perturbative.BMNTwoLoopEnergy

/-! # Independent finite-range planar Yang–Mills check at arbitrary momentum

A one-impurity state on the decompactified chain has position r∈ℤ.
For the physical loop inputs 2Σ(1−P₁) and 2Σ(1−P₂)−8Σ(1−P₁) of
`BMNTwoLoopTrace`, derive the Fourier eigenvalues by literally swapping
the two positions on EVERY bond in any cutoff containing the active bonds.
A single nonzero-p excitation alone is not claimed to be a cyclic trace
state; cyclic sequences obey total momentum zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep
open Real Complex Filter
open scoped BigOperators Topology
set_option linter.unusedSimpArgs false

def bond (d j r : ℤ) (f : ℤ→ℂ) :=f r-f (Equiv.swap j (j+d) r)
def chain (G : Finset ℤ) (d r : ℤ) (f : ℤ→ℂ):=∑j∈G,bond d j r f
def kinetic (d r : ℤ) (f : ℤ→ℂ):=2*f r-f (r+d)-f (r-d)
theorem active_bonds {d : ℤ} (D : 0<d) (r : ℤ) (f : ℤ→ℂ) {G : Finset ℤ} (L : r∈G) (R : r-d∈G) :
    chain G d r f=kinetic d r f:=by
  have h : r≠r-d:=by omega
  have U : ({r,r-d}:Finset ℤ)⊆G:=by simp [Finset.insert_subset_iff,L,R]
  unfold chain
  rw [←Finset.sum_subset U (fun j _ K=>by
    have A : r≠j:=by intro E;subst j;exact K (by simp)
    have B : r≠j+d:=by intro E;apply K;simp [show j=r-d by omega]
    rw [bond,Equiv.swap_apply_of_ne_of_ne A B,sub_self])]
  simp only [Finset.sum_insert (show r∉({r-d}:Finset ℤ) by simpa using h),Finset.sum_singleton,bond,Equiv.swap_apply_left,
    sub_add_cancel,Equiv.swap_apply_right,kinetic];ring

def plane (p : ℝ) (r : ℤ) :=phase ((r:ℝ)*p)
def eigen (p : ℝ) :=4*Real.sin (p/2)^2
theorem cosphase (p : ℝ) : phase p+phase (-p)=2*(Real.cos p:ℂ):=by
  simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
  rw [←Complex.ofReal_cos];ring

theorem finite_frequency {d : ℤ} (D : 0<d) (r : ℤ) (p : ℝ) {G : Finset ℤ} (L : r∈G) (R : r-d∈G) :
    chain G d r (plane p)=((eigen (d*p):ℝ):ℂ)*plane p r:=by
  rw [active_bonds D r _ L R,kinetic];simp only [plane,Int.cast_add,Int.cast_sub,add_mul,sub_mul]
  rw [phase_add,show (r:ℝ)*p-d*p=(r:ℝ)*p+(-(d*p)) by ring,phase_add,show (2:ℂ)*phase (↑r*p)-phase (↑r*p)*phase (↑d*p)-phase (↑r*p)*phase (-(↑d*p))=
    (2-(phase (↑d*p)+phase (-(↑d*p))))*phase (↑r*p) by ring,cosphase]
  have H : 2-2*Real.cos (d*p)=eigen (d*p):=by
    rw [show (d:ℝ)*p=2*((d*p)/2) by ring,Real.cos_two_mul];unfold eigen
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ)≠0)];linarith [Real.sin_sq_add_cos_sq ((d*p)/2)]
  rw [←H];push_cast;ring

theorem two_orders (r : ℤ) (p : ℝ) {G : Finset ℤ} (L : r∈G) (F : r-1∈G) (K : r-2∈G) :
    2*chain G 1 r (plane p)=(8*Real.sin (p/2)^2:ℝ)*plane p r ∧
    2*chain G 2 r (plane p)-8*chain G 1 r (plane p)=(-32*Real.sin (p/2)^4:ℝ)*plane p r:=by
  rw [finite_frequency (d:=1) (by norm_num) _ _ L F,finite_frequency (d:=2) (by norm_num) _ _ L K]
  norm_num only [eigen,Int.cast_one,Int.cast_ofNat,one_mul,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ)≠0)]
  have trig : 8*Real.sin p^2-32*Real.sin (p/2)^2= -32*Real.sin (p/2)^4:=by
    have J : Real.sin p=2*Real.sin (p/2)*Real.cos (p/2):=by convert Real.sin_two_mul (p/2) using 2;ring
    rw [J];linear_combination (32*Real.sin (p/2)^2)*Real.sin_sq_add_cos_sq (p/2)
  constructor
  · push_cast;ring
  · have H:=congrArg Complex.ofReal trig
    push_cast at H ⊢;linear_combination (plane p r)*H

end AdS5CFT4.Perturbative.MagnonRep
#print axioms AdS5CFT4.Perturbative.MagnonRep.two_orders
