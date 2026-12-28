import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic
/-! Actual Hopf charge projection of a free conformal scalar on S³/Z_p,
with trivial flat holonomy. Bidegree (u,v) homogeneous spherical harmonics
have energy (u+v+1)/L, dimension u+v+1 and common Hopf charge u−v.
The standard spherical-harmonic decomposition and conformal-cylinder
free quantization are spectral inputs. The quotient and subsequent
spectral regularization are independent of the bulk soliton. -/
noncomputable section
namespace AdS5CFT4.Gauge.LensScalar
open Complex
open scoped BigOperators
def hopfPhase(p u v:ℕ):ℂ:=exp (((u:ℂ)-v)/(p:ℂ)*(2*Real.pi*I))
def degree(u v:ℕ):ℕ:=u+v
def dim(u v:ℕ):ℕ:=(u+1)*(v+1)-u*v
def modeEnergy(L:ℝ)(u v:ℕ):ℝ:=(u+v+1)/L
theorem actual_dimension(u v:ℕ):dim u v=u+v+1:=by
  have E:(u+1)*(v+1)=u*v+(u+v+1):=by ring
  unfold dim;omega
theorem quotient_phase {p:ℕ}(pp:0<p)(u v:ℕ):
    hopfPhase p u v=1 ↔ ∃ k:ℤ,(u:ℤ)-(v:ℤ)=k*p:=by
  have P: (p:ℂ)≠0:=by exact_mod_cast pp.ne'
  have Z: (2:ℂ)*Real.pi*I≠0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  unfold hopfPhase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    have e:=mul_right_cancel₀ Z h
    have H:((u:ℂ)-v)=(k:ℂ)*p:=(div_eq_iff P).mp e
    exact_mod_cast H
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    have H:((u:ℂ)-v)=(k:ℂ)*p:=by exact_mod_cast h
    rw [(div_eq_iff P).mpr H]
theorem integer_weight_residue {p:ℕ}(pp:0<p)(u v:ℕ):
    (∃ k:ℤ,(u:ℤ)-(v:ℤ)=k*p) ↔ u%p=v%p:=by
  have P:(0:ℤ)<p:=by exact_mod_cast pp
  have U:((u%p:ℕ):ℤ)=(u:ℤ)%p:=by simp
  have V:((v%p:ℕ):ℤ)=(v:ℤ)%p:=by simp
  constructor
  · rintro ⟨k,e⟩
    have H:((u:ℤ)=(v:ℤ)+k*p):=by linarith
    have J:((u:ℤ)%p=(v:ℤ)%p):=by rw [H,Int.add_mul_emod_self_right]
    exact_mod_cast U.trans (J.trans V.symm)
  · intro h
    refine ⟨((u/p:ℕ):ℤ)-((v/p:ℕ):ℤ),?_⟩
    have U':u%p+p*(u/p)=u:=Nat.mod_add_div _ _
    have V':v%p+p*(v/p)=v:=Nat.mod_add_div _ _
    have e:((u%p:ℕ):ℤ)+p*((u/p:ℕ):ℤ)=u:=by exact_mod_cast U'
    have f:((v%p:ℕ):ℤ)+p*((v/p:ℕ):ℤ)=v:=by exact_mod_cast V'
    have g:((u%p:ℕ):ℤ)=((v%p:ℕ):ℤ):=by exact_mod_cast h
    push_cast
    nlinarith
theorem actual_hopf_projection {p:ℕ}(pp:0<p)(u v:ℕ):
    hopfPhase p u v=1 ↔ u%p=v%p:=(quotient_phase pp u v).trans (integer_weight_residue pp u v)
def allowed(p:ℕ):= {x:ℕ×ℕ//x.1%p=x.2%p}
def residueIndex(p:ℕ):=Fin p × (ℕ×ℕ)
def modes {p:ℕ}(pp:0<p):allowed p ≃ residueIndex p where
  toFun x:=⟨⟨x.val.1%p,Nat.mod_lt _ pp⟩,(x.val.1/p,x.val.2/p)⟩
  invFun x:=⟨(x.1.val+p*x.2.1,x.1.val+p*x.2.2),by simp⟩
  left_inv x:=by
    apply Subtype.ext
    change (x.val.1%p+p*(x.val.1/p),x.val.1%p+p*(x.val.2/p))=x.val
    exact Prod.ext (Nat.mod_add_div _ _) (by rw [x.property,Nat.mod_add_div])
  right_inv x:=by
    rcases x with ⟨s,i,j⟩
    apply Prod.ext
    · apply Fin.ext
      change (s.val+p*i)%p=s.val
      simp [Nat.mod_eq_of_lt s.isLt]
    · apply Prod.ext <;> change (s.val+p*_) / p=_ <;>
        rw [Nat.add_mul_div_left _ _ pp,Nat.div_eq_of_lt s.isLt,zero_add]
def shellEnergy(p s n:ℕ):ℕ:=p*n+2*s+1
theorem actual_residue_energy {p:ℕ}(pp:0<p)(s:Fin p)(i j:ℕ)(L:ℝ):
    let x:allowed p := (modes pp).symm (s,(i,j))
    modeEnergy L x.val.1 x.val.2=(shellEnergy p s (i+j):ℝ)/L ∧
      dim x.val.1 x.val.2=shellEnergy p s (i+j):=by
  change modeEnergy L (s.val+p*i) (s.val+p*j)=(shellEnergy p s (i+j):ℝ)/L ∧ dim (s.val+p*i) (s.val+p*j)=shellEnergy p s (i+j)
  rw [actual_dimension]
  unfold modeEnergy shellEnergy
  constructor
  · congr 1;push_cast;ring
  · ring
def pairs(n:ℕ):= {x:ℕ×ℕ//x.1+x.2=n}
def pairCount(n:ℕ):pairs n ≃ Fin (n+1) where
  toFun x:=⟨x.val.1,by have e:=x.property; omega⟩
  invFun i:=⟨(i.val,n-i.val),by have e:=i.isLt;omega⟩
  left_inv x:=by
    apply Subtype.ext
    change (x.val.1,n-x.val.1)=x.val
    exact Prod.ext rfl (by have h:=x.property;omega)
  right_inv i:=by apply Fin.ext;rfl
theorem actual_shell_multiplicity(p s n:ℕ):
    (Fintype.card (Fin (n+1)))*shellEnergy p s n=(n+1)*shellEnergy p s n:=by simp
#print axioms actual_hopf_projection
#print axioms actual_residue_energy
#print axioms pairCount
end AdS5CFT4.Gauge.LensScalar
