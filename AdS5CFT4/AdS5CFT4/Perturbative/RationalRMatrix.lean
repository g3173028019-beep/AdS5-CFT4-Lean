import AdS5CFT4.Perturbative.ThreeMagnonPeriodic

/-! # Rational XXX fundamental R matrix, not a scalar braid tautology

The auxiliary R acts on arbitrary polarizations of two binary spin slots.
The Yang–Baxter identity is checked on arbitrary 2³-component amplitudes,
including both exchange and diagonal terms. The same ordinary swap gives
the nearest-neighbor matrix-polynomial action. The ratio of the antisymmetric
and symmetric R eigenvalues matches the previously derived contact phase in
rapidity variables. No all-loop or full superalgebra R matrix is asserted. -/
namespace AdS5CFT4.Perturbative.XXX
open ThreeMagnon
variable {K : Type*} [CommRing K]
abbrev Pair (K : Type*) := Bool → Bool → K
abbrev Triple (K : Type*) := Bool → Bool → Bool → K

def R (u : K) (f : Pair K) : Pair K := fun a b => u*f a b+f b a
def R12 (u : K) (f : Triple K) : Triple K := fun a b c => R u (fun i j=>f i j c) a b
def R13 (u : K) (f : Triple K) : Triple K := fun a b c => R u (fun i j=>f i b j) a c
def R23 (u : K) (f : Triple K) : Triple K := fun a b c => R u (fun i j=>f a i j) b c

theorem fundamental_Yang_Baxter (u v w : K) (f : Triple K) :
    R12 (u-v) (R13 (u-w) (R23 (v-w) f)) = R23 (v-w) (R13 (u-w) (R12 (u-v) f)) := by
  funext a b c
  simp only [R12,R13,R23,R]
  ring

theorem inversion (u : K) (f : Pair K) :
    R u (R (-u) f)=fun a b=>(1-u^2)*f a b := by
  funext a b
  simp only [R];ring

theorem spin_channels (u : K) (f g : Pair K) (hs : ∀ a b, f b a=f a b)
    (ha : ∀ a b,g b a= -g a b) :
    (∀ a b,R u f a b=(u+1)*f a b) ∧ (∀ a b,R u g a b=(u-1)*g a b) := by
  exact ⟨fun a b=>by rw [R,hs a b];ring,fun a b=>by rw [R,ha a b];ring⟩

theorem pair_deriv (f : Pair ℂ) (a b : Bool) : HasDerivAt (fun u =>R u f a b) (f a b) 0 := by
  simpa [R,Pi.mul_def] using (((hasDerivAt_id (0:ℂ)).mul_const (f a b)).add_const (f b a))

theorem color_logarithmic_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Pol ι ℂ →+* ℂ) (w : Word) (a b : Bool) :
    φ (localBond a (b::w)) = φ (obs (a::b::w)) -
      R 0 (fun i j=>deriv (fun u=>R u (fun p q=>φ (obs (p::q::w))) i j) 0) a b := by
  simp [localBond,R,(pair_deriv ..).deriv]

noncomputable def rapid (u : ℂ) := (u+1)/(2*(u-1))

theorem contact_eigenvalue_ratio (u v : ℂ) (hu : u≠1) (hv : v≠1) (hD : D u v≠0) :
    scatter u v = (rapid u-rapid v-1)/(rapid u-rapid v+1) := by
  have a : u-1≠0 := sub_ne_zero.mpr hu
  have b : v-1≠0 := sub_ne_zero.mpr hv
  have F : (rapid u-rapid v)*(u-1)*(v-1)=v-u := by unfold rapid;field_simp;ring
  have E : (rapid u-rapid v+1)*(u-1)*(v-1)=D u v := by unfold D;linear_combination F
  have M : (rapid u-rapid v-1)*(u-1)*(v-1)= -D v u := by unfold D;linear_combination F
  have e : rapid u-rapid v+1≠0 := by intro h;rw [h,zero_mul,zero_mul] at E;exact hD E.symm
  rw [scatter,div_eq_div_iff hD e,←M,←E]
  ring

end AdS5CFT4.Perturbative.XXX
#print axioms AdS5CFT4.Perturbative.XXX.fundamental_Yang_Baxter
#print axioms AdS5CFT4.Perturbative.XXX.contact_eigenvalue_ratio
