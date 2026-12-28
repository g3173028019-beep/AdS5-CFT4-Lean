import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # First screened magnetic stratum: resolved two-to-zero monopole
The selected U(1) ADHM quotient has I=(I₀,I₁) ≠ 0, J=(J₀,J₁),
I·J=0, modulo I↦uI,J↦J/u. Its two affine charts exhibit the cotangent
transition and the exact torus tangent characters. The physics input is
that this equivariant index weights the screened 't Hooft sector,
not the much stronger conjectural formula for arbitrary magnetic weight. -/
noncomputable section
namespace AdS5CFT4.Localization.BubbleResolution
structure Data where
  i0 : ℂ
  i1 : ℂ
  j0 : ℂ
  j1 : ℂ
  level : i0*j0+i1*j1=0
  stable : i0≠0 ∨ i1≠0
def same (x y : Data) := ∃a:ℂ,a≠0 ∧ y.i0=a*x.i0 ∧ y.i1=a*x.i1 ∧ a*y.j0=x.j0 ∧ a*y.j1=x.j1
def north (w f : ℂ) : Data := ⟨1,w,-w*f,f,by ring,Or.inl one_ne_zero⟩
def south (v q : ℂ) : Data := ⟨v,1,q,-v*q,by ring,Or.inr one_ne_zero⟩
def chartN (x : Data) := (x.i1/x.i0,x.i0*x.j1)
def chartS (x : Data) := (x.i0/x.i1,x.i1*x.j0)
theorem coverN (x : Data) (h : x.i0≠0) : same x (north (chartN x).1 (chartN x).2) := by
  refine ⟨x.i0⁻¹,inv_ne_zero h,?_,?_,?_,?_⟩ <;>simp only [north,chartN] <;>field_simp [h]
  linear_combination -x.level
theorem coverS (x : Data) (h : x.i1≠0) : same x (south (chartS x).1 (chartS x).2) := by
  refine ⟨x.i1⁻¹,inv_ne_zero h,?_,?_,?_,?_⟩ <;>simp only [south,chartS] <;>field_simp [h]
  linear_combination -x.level
theorem transition (w f : ℂ) (hw : w≠0) : chartS (north w f)=(1/w,-w^2*f) := by simp [chartS,north];ring

def act (d t : ℂ) (hd : d≠0) (x : Data) : Data where
  i0 := x.i0
  i1 := d*x.i1
  j0 := t*x.j0
  j1 := (t/d)*x.j1
  level := by field_simp [hd];linear_combination t*x.level
  stable := x.stable.imp id (fun p ↦mul_ne_zero hd p)

theorem actionN (d t : ℂ) (hd : d≠0) (x : Data) : chartN (act d t hd x)=
    (d*(chartN x).1,(t/d)*(chartN x).2) := by unfold chartN act;congr 1 <;>ring
theorem actionS (d t : ℂ) (hd : d≠0) (x : Data) : chartS (act d t hd x)=
    (d⁻¹*(chartS x).1,(t*d)*(chartS x).2) := by unfold chartS act;simp only [div_mul_eq_div_div,div_eq_mul_inv, mul_inv_rev];congr 1 <;>ring

theorem fixed (d t : ℂ) (hd : d≠0) (dn : d≠1) (td : t≠d) (tp : t*d≠1) (x : Data) :
    same x (act d t hd x) ↔ (x.i0≠0 ∧ x.i1=0 ∧ x.j0=0 ∧ x.j1=0) ∨
      (x.i1≠0 ∧ x.i0=0 ∧ x.j0=0 ∧ x.j1=0) := by
  constructor
  · rintro ⟨a,ha,I0,I1,J0,J1⟩
    change x.i0=a*x.i0 at I0;change d*x.i1=a*x.i1 at I1
    change a*(t*x.j0)=x.j0 at J0;change a*(t/d*x.j1)=x.j1 at J1
    rcases x.stable with N|S
    · have A : a=1 := mul_right_cancel₀ N (by simpa using I0.symm)
      subst a;simp only [one_mul] at I1 J1
      have i : x.i1=0 := by by_contra nz;exact dn (mul_right_cancel₀ nz (by simpa using I1))
      have l := x.level;rw [i,zero_mul,add_zero] at l
      have j : x.j1=0 := by by_contra nz;have q : t/d=1 := mul_right_cancel₀ nz (by simpa using J1);exact td ((div_eq_one_iff_eq hd).mp q)
      exact Or.inl ⟨N,i,(mul_eq_zero.mp l).resolve_left N,j⟩
    · have A := mul_right_cancel₀ S I1
      subst a
      have i : x.i0=0 := by by_contra nz;exact dn (mul_right_cancel₀ nz (by simpa using I0.symm))
      have l := x.level;rw [i,zero_mul,zero_add] at l
      have j : x.j0=0 := by by_contra nz;exact tp (mul_right_cancel₀ nz (by rw [mul_comm t d,mul_assoc, J0,one_mul]))
      exact Or.inr ⟨S,i,j,(mul_eq_zero.mp l).resolve_left S⟩
  · rintro (⟨h,a,b,c⟩|⟨h,a,b,c⟩)
    · exact ⟨1,one_ne_zero,by simp [act],by simp [act,a],by simp [act,b],by simp [act,c]⟩
    · exact ⟨d,hd,by simp [act,a],rfl,by simp [act,b],by simp [act,c]⟩

def localIndex (m a b : ℂ) := ((1-m*a)*(1-m*b))/((1-a)*(1-b))
def index (d t m : ℂ) := localIndex m d (t/d)+localIndex m d⁻¹ (t*d)
theorem massless (d t : ℂ) (hd : d≠0) (dn : d≠1) (td : t≠d) (tp : t*d≠1) : index d t 1=2 := by
  have core (a b : ℂ) (a1 : a≠1) (b1 : b≠1) : localIndex 1 a b=1 := by
    unfold localIndex;simp [div_self (mul_ne_zero (sub_ne_zero.mpr (Ne.symm a1)) (sub_ne_zero.mpr (Ne.symm b1)))]
  rw [index,core d _ dn (fun h ↦td ((div_eq_one_iff_eq hd).mp h)),core _ _ (by simpa using dn) tp];norm_num

#print axioms fixed
#print axioms massless
end AdS5CFT4.Localization.BubbleResolution
