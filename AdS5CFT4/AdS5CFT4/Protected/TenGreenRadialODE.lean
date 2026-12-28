import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! A separate ordinary derivative proof of the radial equation of
every resolved scalar KK Green coefficient. Use D=r∂r and the exact
hyperbolic radial Laplacian D²−4(1+r²)/(1−r²)D, as follows from
the radial sinh⁴ volume. The derivatives used below are real
derivatives on the open radial interval, not formal symbols. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Radial
open Filter Set Real
open scoped Topology
def basis (m p:ℕ)(r:ℝ):ℝ:=r^(m+1)/(1-r^2)^(p+1)
def D (f:ℝ→ℝ)(r:ℝ):ℝ:=r*deriv f r
lemma den_pos {r:ℝ}(hr:r∈Ioo (0:ℝ) 1):0<1-r^2:=by rcases hr with ⟨h,j⟩;nlinarith
lemma basis_deriv (m p:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):
    HasDerivAt (basis m p)
      (((m:ℝ)+1)*r^m/(1-r^2)^(p+1)+2*((p:ℝ)+1)*r^(m+2)/(1-r^2)^(p+2)) r:=by
  have R:HasDerivAt (fun x:ℝ=>x) 1 r:=hasDerivAt_id r
  have E:HasDerivAt (fun x:ℝ=>1-x^2) (-2*r) r:=by
     convert (hasDerivAt_const r (1:ℝ)).sub (R.pow 2) using 1 <;> norm_num <;>ring
  have H:=(R.pow (m+1)).div (E.pow (p+1)) (pow_ne_zero _ (den_pos h).ne')
  convert H using 1
  · rfl
  · push_cast
    simp only [Pi.pow_apply,Nat.add_sub_cancel,mul_one,pow_succ,Pi.sub_apply,Pi.one_apply]
    have J:1-r^2≠0:=(den_pos h).ne'
    have K:(1-r^2)^p≠0:=pow_ne_zero _ J
    field_simp [J,K]
    ring
lemma d_basis (m p:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):
    D (basis m p) r=((m:ℝ)+1)*basis m p r+2*((p:ℝ)+1)*basis (m+2) (p+1) r:=by
  unfold D
  rw [(basis_deriv m p h).deriv]
  unfold basis
  simp only [pow_succ]
  ring
lemma dif_basis (m p:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (basis m p) r:=
   (basis_deriv m p h).differentiableAt
lemma D_eq_of_eventuallyEq {f g:ℝ→ℝ}{r:ℝ}(h:f=ᶠ[𝓝 r]g):D f r=D g r:=by
  unfold D;rw [h.deriv_eq]
lemma D_add {f g:ℝ→ℝ}{r:ℝ}(hf:DifferentiableAt ℝ f r)(hg:DifferentiableAt ℝ g r):
    D (fun x=>f x+g x) r=D f r+D g r:=by
  unfold D
  change r*deriv (f+g) r=_
  rw [deriv_add hf hg];ring
lemma D_sub {f g:ℝ→ℝ}{r:ℝ}(hf:DifferentiableAt ℝ f r)(hg:DifferentiableAt ℝ g r):
    D (fun x=>f x-g x) r=D f r-D g r:=by
  unfold D
  change r*deriv (f-g) r=_
  rw [deriv_sub hf hg];ring
lemma D_scale (c:ℝ){f:ℝ→ℝ}{r:ℝ}(hf:DifferentiableAt ℝ f r):
    D (fun x=>c*f x) r=c*D f r:=by unfold D;rw [deriv_const_mul c hf];ring
def raw (k:ℕ)(r:ℝ):ℝ:=
    ((k:ℝ)+3)*basis (k+3) 2 r-((k:ℝ)+1)*basis (k+5) 2 r
def first (k:ℕ)(r:ℝ):ℝ:=
    ((k:ℝ)+3)*(((k:ℝ)+4)*basis (k+3) 2 r+6*basis (k+5) 3 r)-
    ((k:ℝ)+1)*(((k:ℝ)+6)*basis (k+5) 2 r+6*basis (k+7) 3 r)
lemma actual_first (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):D (raw k) r=first k r:=by
  unfold raw first
  rw [D_sub ((dif_basis (k+3) 2 h).const_mul _) ((dif_basis (k+5) 2 h).const_mul _),
      D_scale _ (dif_basis (k+3) 2 h),D_scale _ (dif_basis (k+5) 2 h),
      d_basis (k+3) 2 h,d_basis (k+5) 2 h]
  push_cast
  ring
lemma first_chart (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):
    D (D (raw k)) r=D (first k) r:=by
  apply D_eq_of_eventuallyEq
  filter_upwards [IsOpen.mem_nhds isOpen_Ioo h] with x hx
  exact actual_first k hx
lemma actual_second (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):
    D (D (raw k)) r=
    ((k:ℝ)+3)*(((k:ℝ)+4)*(((k:ℝ)+4)*basis (k+3) 2 r+6*basis (k+5) 3 r)+
        6*(((k:ℝ)+6)*basis (k+5) 3 r+8*basis (k+7) 4 r))-
    ((k:ℝ)+1)*(((k:ℝ)+6)*(((k:ℝ)+6)*basis (k+5) 2 r+6*basis (k+7) 3 r)+
        6*(((k:ℝ)+8)*basis (k+7) 3 r+8*basis (k+9) 4 r)):=by
  rw [first_chart k h]
  let U:=fun x:ℝ=>((k:ℝ)+4)*basis (k+3) 2 x+6*basis (k+5) 3 x
  let V:=fun x:ℝ=>((k:ℝ)+6)*basis (k+5) 2 x+6*basis (k+7) 3 x
  have F (m p:ℕ):DifferentiableAt ℝ (basis m p) r:=dif_basis m p h
  have hu:DifferentiableAt ℝ U r:=((F (k+3) 2).const_mul _).add ((F (k+5) 3).const_mul _)
  have hv:DifferentiableAt ℝ V r:=((F (k+5) 2).const_mul _).add ((F (k+7) 3).const_mul _)
  change D (fun x=>((k:ℝ)+3)*U x-((k:ℝ)+1)*V x) r=_
  rw [D_sub (hu.const_mul _) (hv.const_mul _),D_scale _ hu,D_scale _ hv]
  unfold U V
  rw [D_add ((F (k+3) 2).const_mul ((k:ℝ)+4)) ((F (k+5) 3).const_mul 6),
      D_add ((F (k+5) 2).const_mul ((k:ℝ)+6)) ((F (k+7) 3).const_mul 6)]
  rw [D_scale _ (F (k+3) 2),D_scale _ (F (k+5) 3),
      D_scale _ (F (k+5) 2),D_scale _ (F (k+7) 3)]
  rw [d_basis _ _ h,d_basis _ _ h,d_basis _ _ h,d_basis _ _ h]
  push_cast
  ring
theorem genuine_radial_eq (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):
    D (D (raw k)) r-4*(1+r^2)/(1-r^2)*D (raw k) r=(k:ℝ)*((k:ℝ)+4)*raw k r:=by
  rw [actual_second k h,actual_first k h]
  unfold raw first basis
  simp only [Nat.add_assoc,pow_add]
  have J:1-r^2≠0:=(den_pos h).ne'
  field_simp [J]
  ring
#print axioms genuine_radial_eq
end AdS5CFT4.Protected.TenGreen.Radial
