import AdS5CFT4.SUSY.TwistSixLightconeLimit
import AdS5CFT4.SUSY.TwistSixTreeDescendants

/-! # A scalar twist-four descendant is precisely one twist-six primary
For the real equal-external Gauss seeds F_h=₂F₁(h,h;2h;z), derive the
contiguous relation of F₃,F₄,F₅ and zF₄′ directly on the convergence
disk. The terms at n=0 and n=1 cancel; no truncation in collinear level. -/
open Real Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace AdS5CFT4.SUSY.MixedString
open Blocks PositiveBlock MixedTree MixedDesc MixedCross OneLoopLC

def scalarSlope (z:ℝ):=((slope (gauss 4 4 8)).sum (z:ℂ)).re
def dc (n:ℕ):ℝ:=n*coeff 4 n

theorem scalar_jet {z:ℝ}(p:0≤z)(h:z<1):
    HasDerivAt seed4 (scalarSlope z) z ∧ HasSum (seq dc z) (z*scalarSlope z):=by
  have D:‖(z:ℂ)‖ₑ<1:=by apply ENNReal.coe_lt_coe.mpr;change ‖(z:ℂ)‖<1;simpa [Complex.norm_real,abs_of_nonneg p] using h
  have R:‖(z:ℂ)‖ₑ<(gauss 4 4 8).radius:=D.trans_le (gauss_radius 4 4 8 (by intro n t;have a:=congrArg Complex.re t;simp at a;linarith [Nat.cast_nonneg (α:=ℝ) n]))
  refine ⟨(slope_deriv _ R).real_of_complex,?_⟩
  have S:=Complex.reCLM.hasSum (euler_sum (gauss 4 4 8) R)
  have K(n:ℕ):((coeff 4 n:ℝ):ℂ)=(gauss 4 4 8).coeff n:=by convert complex_coeff (h:=(4:ℝ)) (by norm_num) n using 1 <;>norm_num
  simp_rw [←K] at S
  convert S using 1
  · funext n;unfold OneLoopLC.seq dc;push_cast;norm_num [Complex.mul_re];exact Or.inl (by rw [←Complex.ofReal_pow,Complex.ofReal_re])
  · unfold scalarSlope;norm_num [Complex.mul_re]

theorem r3 (n:ℕ):coeff 3 n=30*(n+1:ℝ)*(n+2)/((n+3)*(n+4)*(n+5)):=by
  induction n with
  | zero=>norm_num [coeff]
  | succ n ih=>rw [coeff,ih];unfold step;push_cast;field_simp;ring
theorem r4 (n:ℕ):coeff 4 n=140*(n+1:ℝ)*(n+2)*(n+3)/((n+4)*(n+5)*(n+6)*(n+7)):=by
  induction n with
  | zero=>norm_num [coeff]
  | succ n ih=>rw [coeff,ih];unfold step;push_cast;field_simp;ring
theorem r5 (n:ℕ):coeff 5 n=630*(n+1:ℝ)*(n+2)*(n+3)*(n+4)/((n+5)*(n+6)*(n+7)*(n+8)*(n+9)):=by
  induction n with
  | zero=>norm_num [coeff]
  | succ n ih=>rw [coeff,ih];unfold step;push_cast;field_simp;ring

theorem contiguous_coeff (n:ℕ):coeff 4 n-dc n-coeff 3 n+shifted dc 1 n+3/2*shifted (coeff 4) 1 n=
    32/63*shifted (coeff 5) 2 n:=by
  cases n with
  | zero=>norm_num [dc,shifted,coeff]
  | succ n=>
    cases n with
    | zero=>norm_num [dc,shifted,coeff,step]
    | succ n=>
      simp only [shifted,show 1≤n+1+1 by omega,show 2≤n+1+1 by omega,if_pos,
         show n+1+1-1=n+1 by omega,show n+1+1-2=n by omega,dc,r3,r4,r5]
      push_cast;field_simp;ring

theorem contiguous {z:ℝ}(p:0<z)(h:z<1):
    jetOf (seed4 z) 1 (scalarSlope z) z=(32/63)*series 5 z:=by
  have A:HasSum (seq (coeff 4) z) (seed4 z):=by rw [seed_eq p.le h];exact real_sum (by norm_num) p.le h
  have B:HasSum (seq (coeff 3) z) (f z):=by rw [f_agree p.le h];exact real_sum (by norm_num) p.le h
  have C:HasSum (seq (coeff 5) z) (series 5 z):=real_sum (by norm_num) p.le h
  have D:=(scalar_jet p.le h).2
  have lhs:=((((A.sub D).sub B).add (translate D 1)).add ((translate A 1).mul_left (3/2:ℝ)))
  have rhs:=(translate C 2).mul_left (32/63:ℝ)
  have E:seed4 z-z*scalarSlope z-f z+z^1*(z*scalarSlope z)+3/2*(z^1*seed4 z)=32/63*(z^2*series 5 z):=by
    apply HasSum.unique lhs (rhs.congr_fun ?_)
    intro n;change z^n*coeff 4 n-z^n*dc n-z^n*coeff 3 n+z^n*shifted dc 1 n+3/2*(z^n*shifted (coeff 4) 1 n)=32/63*(z^n*shifted (coeff 5) 2 n)
    linear_combination z^n*contiguous_coeff n
  unfold jetOf;field_simp [p.ne'] at E ⊢;linear_combination E

#print axioms contiguous
end AdS5CFT4.SUSY.MixedString
