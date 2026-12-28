import AdS5CFT4.Localization.DGWGeneratingTaylor
/-! # Exact coefficient extraction of the rank differential relation
No all-rank physical identification is assumed: this is the
local Taylor consequence for actual smooth functions satisfying the
z-cleared generating equation. The physical generating function is
verified separately.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWGeneratingTaylor
def weightedPoly(k:ℕ)(c:ℕ→ℝ)(f:ℝ→ℝ)(z:ℝ):ℝ:=
  ∑i∈range k,c i*shifted i f z

theorem weighted_diff{n:ℕ}{f:ℝ→ℝ}(F:ContDiffAt ℝ n f 0)(c:ℕ→ℝ)(k:ℕ):
    ContDiffAt ℝ n (weightedPoly k c f) 0:=by
  induction k with
  | zero=>
    rw [show weightedPoly 0 c f=(fun _:ℝ↦(0:ℝ)) from funext (fun z↦by simp [weightedPoly])]
    exact contDiffAt_const
  | succ k ih=>
    have E:weightedPoly (k+1) c f=fun z↦weightedPoly k c f z+c k*shifted k f z:=by
      funext z;simp [weightedPoly,sum_range_succ]
    rw [E]
    apply ih.add
    unfold shifted
    fun_prop
theorem coeff_weighted{n:ℕ}{f:ℝ→ℝ}(F:ContDiffAt ℝ n f 0)(c:ℕ→ℝ)(k:ℕ):
    coeff n (weightedPoly k c f)=∑i∈range k,c i*(if i≤n then coeff (n-i) f else 0):=by
  induction k with
  | zero=>
    rw [show weightedPoly 0 c f=(fun _:ℝ↦(0:ℝ)) from funext (fun z↦by simp [weightedPoly])]
    cases n <;> simp [coeff,iteratedDeriv_const]
  | succ k ih=>
    have E:weightedPoly (k+1) c f=fun z↦weightedPoly k c f z+c k*shifted k f z:=by
      funext z;simp [weightedPoly,sum_range_succ]
    rw [E,coeff_add n (weighted_diff F c k) (by unfold shifted;fun_prop),
      coeff_scale,coeff_shift k F,ih,sum_range_succ]

def c1 : ℕ→ℝ
| 1 => -2
| 2 => -2
| 3 => 4
| _ => 0
def c2 : ℕ→ℝ
| 2 => 1
| 3 => -2
| 4 => 1
| _ => 0
def rhs(f:ℝ→ℝ)(z:ℝ):ℝ:=
  2*(1+z+z^2)*f z+2*z*(z-1)*(2*z+1)*(deriv f z)+z^2*(z-1)^2*(deriv (deriv f) z)

theorem rhs_form(f:ℝ→ℝ):
   rhs f=fun z↦weightedPoly 3 (fun _↦2) f z+
    weightedPoly 4 c1 (deriv f) z+weightedPoly 5 c2 (deriv (deriv f)) z:=by
  funext z
  simp [rhs,weightedPoly,sum_range_succ,shifted,c1,c2]
  ring
theorem coeff_rhs(n:ℕ){f:ℝ→ℝ}
    (F:ContDiffAt ℝ (n+4:ℕ) f 0)
    (G:ContDiffAt ℝ (n+4:ℕ) (deriv f) 0)
    (H:ContDiffAt ℝ (n+4:ℕ) (deriv (deriv f)) 0):
    coeff (n+4) (rhs f)=
      (n+3:ℕ)*(n+2:ℕ)*coeff (n+4) f-
      2*((n+3:ℕ)^2-1:ℝ)*coeff (n+3) f+
      (n+3:ℕ)*(n+4:ℕ)*coeff (n+2) f:=by
  have A:=weighted_diff F (fun _↦2) 3
  have B:=weighted_diff G c1 4
  have C:=weighted_diff H c2 5
  rw [rhs_form,coeff_add _ (A.add B) C,coeff_add _ A B,
    coeff_weighted F,coeff_weighted G,coeff_weighted H]
  simp only [sum_range_succ,sum_range_zero,zero_add,c1,c2]
  have E0:0≤n+4:=by omega
  have E1:1≤n+4:=by omega
  have E2:2≤n+4:=by omega
  have E3:3≤n+4:=by omega
  have E4:4≤n+4:=by omega
  simp only [if_pos E0,if_pos E1,if_pos E2,if_pos E3,if_pos E4,
    Nat.sub_zero,show n+4-1=n+3 by omega,
    show n+4-2=n+2 by omega,show n+4-3=n+1 by omega,
    show n+4-4=n by omega,zero_mul,zero_add,one_mul]
  rw [coeff_deriv,coeff_deriv,coeff_deriv]
  repeat rw [coeff_second]
  push_cast
  ring

/-- All ranks N=n+3 for the actual local functions. N=2 is a
separate edge, checked previously on the literal finite kernel. -/
theorem rank_recurrence(n:ℕ){f l:ℝ→ℝ}
    (F:ContDiffAt ℝ (n+4:ℕ) f 0)
    (G:ContDiffAt ℝ (n+4:ℕ) (deriv f) 0)
    (H:ContDiffAt ℝ (n+4:ℕ) (deriv (deriv f)) 0)
    (L:ContDiffAt ℝ (n+4:ℕ) l 0)
    (E:shifted 1 l=ᶠ[𝓝 (0:ℝ)]rhs f):
    coeff (n+3) l=
      (n+3:ℕ)*(n+2:ℕ)*coeff (n+4) f-
      2*((n+3:ℕ)^2-1:ℝ)*coeff (n+3) f+
      (n+3:ℕ)*(n+4:ℕ)*coeff (n+2) f:=by
  have J:=coeff_eventual (n+4) E
  rw [coeff_shift 1 L,if_pos (by omega : 1≤n+4),show n+4-1=n+3 by omega,
    coeff_rhs n F G H] at J
  exact J
#print axioms coeff_weighted
#print axioms rank_recurrence
end AdS5CFT4.Localization.DGWGeneratingTaylor
