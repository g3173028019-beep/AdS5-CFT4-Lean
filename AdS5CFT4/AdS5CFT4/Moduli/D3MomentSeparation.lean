import AdS5CFT4.Moduli.D3CoulombMoments
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite

/-! A single complex null SO(6) polarization separates *whole real
six-vectors* on any prescribed finite support, simultaneously across
two candidate vacua. Here q=(1,i,t,it,t²,it²); nonidentical positions
can collide only at a root of a nonzero polynomial of degree at most
two. The parameter can be a nonnegative integer. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Tomography
open Matrix Complex Polynomial Filter
open scoped BigOperators Polynomial
def curve(t:ℂ):Polar:=![1,I,t,I*t,t^2,I*t^2]
def block(x:RealSix)(a b:Fin 6):ℂ:=(x a:ℂ)+I*(x b:ℂ)
def code(x:RealSix):ℂ[X]:=C (block x 0 1)+C (block x 2 3)*X+C (block x 4 5)*X^2

theorem curve_null(t:ℂ):qsq (curve t)=0 :=by
  simp [qsq,curve,Fin.sum_univ_succ,Complex.I_sq,mul_pow] <;> ring
theorem evaluates(x:RealSix)(t:ℂ):polarRoot (curve t) x=(code x).eval t :=by
  simp [polarRoot,curve,code,block,Fin.sum_univ_succ]; ring
theorem components (x:RealSix) :
    (code x).coeff 0=block x 0 1 ∧ (code x).coeff 1=block x 2 3 ∧ (code x).coeff 2=block x 4 5 :=by
  simp only [code,coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow];norm_num
theorem block_re(x:RealSix)(a b:Fin 6):(block x a b).re=x a :=by simp [block]
theorem block_im(x:RealSix)(a b:Fin 6):(block x a b).im=x b :=by simp [block]
theorem inject_code : Function.Injective code :=by
  intro x y eq
  obtain ⟨a,b,c⟩:=components x; obtain ⟨e,f,g⟩:=components y
  rw [eq,e] at a; rw [eq,f] at b; rw [eq,g] at c
  funext i; fin_cases i <;> first |
    simpa [block_re,block_im] using congrArg Complex.re a.symm |
    simpa [block_re,block_im] using congrArg Complex.im a.symm |
    simpa [block_re,block_im] using congrArg Complex.re b.symm |
    simpa [block_re,block_im] using congrArg Complex.im b.symm |
    simpa [block_re,block_im] using congrArg Complex.re c.symm |
    simpa [block_re,block_im] using congrArg Complex.im c.symm

theorem pick_direction (S:Finset RealSix) :
    ∃t:ℕ,Set.InjOn (polarRoot (curve t)) (S:Set RealSix) :=by
  classical
  have each (x y:S) : ∀ᶠ t:ℂ in Filter.cofinite,
      polarRoot (curve t) x.val=polarRoot (curve t) y.val→x=y :=by
    by_cases h:x=y
    · simp [h]
    · have neq:code x.val-code y.val≠0:=sub_ne_zero.mpr fun e↦h (Subtype.ext (inject_code e))
      filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite neq] with t ht
      intro eq; apply False.elim; apply ht; simp [Polynomial.eval_sub,←evaluates,eq]
  have ef:∀ᶠ t:ℂ in Filter.cofinite,∀x y:S,polarRoot (curve t) x.val=polarRoot (curve t) y.val→x=y :=
    Filter.eventually_all.mpr fun x↦ Filter.eventually_all.mpr fun y↦each x y
  have inj:Function.Injective ((↑):ℕ→ℂ):=Nat.cast_injective
  obtain ⟨t,ht⟩:= (inj.tendsto_cofinite.eventually ef).exists
  exact ⟨t,fun x hx y hy e↦congrArg Subtype.val (ht ⟨x,hx⟩ ⟨y,hy⟩ e)⟩

#print axioms pick_direction
end AdS5CFT4.Moduli.Multipoles.Tomography
