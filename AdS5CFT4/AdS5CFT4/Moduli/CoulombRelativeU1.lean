import AdS5CFT4.Moduli.D3ProbeQuartic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Basis
noncomputable section
namespace AdS5CFT4.Moduli.RelativeU1
open Matrix Finset Real
open scoped BigOperators Matrix
abbrev I (m n:ℕ):=Fin m⊕Fin n

def reduced (m n:ℕ):ℝ:=(m:ℝ)*n/((m:ℝ)+n)
def coeff (m n:ℕ):I m n→ℝ
 | .inl _ => (n:ℝ)/((m:ℝ)+n)
 | .inr _ => -(m:ℝ)/((m:ℝ)+n)
def generator(m n:ℕ):Matrix (I m n) (I m n) ℂ:=diagonal (fun i=>(coeff m n i:ℂ))
theorem actual_trace_zero {m n:ℕ}(mp:0<m)(np:0<n):(generator m n).trace=0:=by
  have M:0<(m:ℝ):=by exact_mod_cast mp
  have N:0<(n:ℝ):=by exact_mod_cast np
  unfold generator
  rw [trace_diagonal,Fintype.sum_sum_type]
  simp [coeff,nsmul_eq_mul]
  push_cast
  field_simp [show (m:ℂ)+n≠0 by exact_mod_cast (add_pos M N).ne'] <;>ring

theorem actual_relative_norm {m n:ℕ}(mp:0<m)(np:0<n):
    ((generator m n*generator m n).trace).re=reduced m n:=by
  have M:0<(m:ℝ):=by exact_mod_cast mp
  have N:0<(n:ℝ):=by exact_mod_cast np
  have E:(generator m n*generator m n).trace=(reduced m n:ℂ):=by
    unfold generator reduced
    rw [diagonal_mul_diagonal,trace_diagonal,Fintype.sum_sum_type]
    simp [coeff,nsmul_eq_mul]
    push_cast
    field_simp [show (m:ℂ)+n≠0 by exact_mod_cast (add_pos M N).ne'] <;>ring
  rw [E,Complex.ofReal_re]

def crossUnit{m n:ℕ}(a:Fin m)(b:Fin n):Matrix (I m n) (I m n) ℂ:=Matrix.single (.inl a) (.inr b) 1
theorem actual_cross_charge {m n:ℕ}(mp:0<m)(np:0<n)(a:Fin m)(b:Fin n):
   generator m n*crossUnit a b-crossUnit a b*generator m n=crossUnit a b:=by
  have M:0<(m:ℝ):=by exact_mod_cast mp
  have N:0<(n:ℝ):=by exact_mod_cast np
  have C:((n:ℝ)/((m:ℝ)+n))-(-(m:ℝ)/((m:ℝ)+n))=1:=by
    field_simp [(add_pos M N).ne'] <;>ring
  unfold generator
  ext i j
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,crossUnit,Matrix.single_apply]
  by_cases h:i=Sum.inl a ∧ j=Sum.inr b
  · obtain ⟨rfl,rfl⟩:=h
    simp [coeff,←Complex.ofReal_sub,C]
    field_simp [show (m:ℂ)+n≠0 by exact_mod_cast (add_pos M N).ne'] <;>ring
  · have e:¬(Sum.inl a=i ∧ Sum.inr b=j):=fun z=>h ⟨z.1.symm,z.2.symm⟩
    simp [e,h]

def relativeCoupling(g:ℝ)(m n:ℕ):ℝ:=g/sqrt (reduced m n)
lemma reduced_pos{m n:ℕ}(mp:0<m)(np:0<n):0<reduced m n:=by
  have M:0<(m:ℝ):=by exact_mod_cast mp
  have N:0<(n:ℝ):=by exact_mod_cast np
  unfold reduced;positivity

theorem actual_canonical_kinetic{m n:ℕ}{g:ℝ}(mp:0<m)(np:0<n)(gn:g≠0):
   ((generator m n*generator m n).trace).re/g^2=((relativeCoupling g m n)^2)⁻¹:=by
  rw [actual_relative_norm mp np]
  unfold relativeCoupling
  rw [div_pow,sq_sqrt (reduced_pos mp np).le]
  field_simp [gn,(reduced_pos mp np).ne']

def commonVelocity(m n:ℕ)(u v:ℝ):ℝ:=((m:ℝ)*u+n*v)/((m:ℝ)+n)
theorem actual_two_stack_kinetic {m n:ℕ}(mp:0<m)(np:0<n)(u v:ℝ):
   (m:ℝ)*u^2+n*v^2=((m:ℝ)+n)*(commonVelocity m n u v)^2+reduced m n*(u-v)^2:=by
  have M:0<(m:ℝ):=by exact_mod_cast mp
  have N:0<(n:ℝ):=by exact_mod_cast np
  unfold commonVelocity reduced
  field_simp [(add_pos M N).ne'] <;>ring

theorem actual_D3_relative_inertia {m n:ℕ}{gs α:ℝ}(mp:0<m)(np:0<n)(gp:0<gs)(ap:0<α)(u v:ℝ):
    Probe4.tension3 gs α*(stringScale α)^2*((m:ℝ)*u^2+n*v^2)/2=
     (((m:ℝ)+n)*(commonVelocity m n u v)^2+reduced m n*(u-v)^2)/(4*π*gs):=by
  rw [actual_two_stack_kinetic mp np]
  unfold Probe4.tension3 stringScale
  field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring

/-- Integer cocharacter entries central in *each* block. Take the reduced
coprime block ranks a,b and positive common multiplicity d; arbitrary
mixed non-Abelian cocharacters are deliberately not restricted here. -/
theorem actual_pure_center_lattice {a b d:ℕ}(ap:0<a)(bp:0<b)(dp:0<d)(cop:Nat.Coprime a b)(p q:ℤ):
    (d:ℤ)*(a:ℤ)*p+(d:ℤ)*(b:ℤ)*q=0 ↔ ∃k:ℤ,p=(b:ℤ)*k ∧ q= -(a:ℤ)*k:=by
  have dn:(d:ℤ)≠0:=by exact_mod_cast dp.ne'
  have bn:(b:ℤ)≠0:=by exact_mod_cast bp.ne'
  constructor
  · intro H
    have E:(a:ℤ)*p+(b:ℤ)*q=0:=by
      apply (mul_left_cancel₀ dn)
      linear_combination H
    have G:Int.gcd (b:ℤ) (a:ℤ)=1:=by simpa [Nat.Coprime] using cop.symm
    have D:(b:ℤ)∣(a:ℤ)*p:=⟨-q,by linear_combination E⟩
    obtain ⟨k,K⟩:=Int.dvd_of_dvd_mul_right_of_gcd_one D G
    refine ⟨k,K,?_⟩
    rw [K] at E
    apply (mul_left_cancel₀ bn)
    linear_combination E
  · rintro ⟨k,rfl,rfl⟩;ring

theorem pure_center_magnetic_gap {a b d:ℕ}(ap:0<a)(bp:0<b)(dp:0<d)(cop:Nat.Coprime a b)(p q:ℤ)
   (H:(d:ℤ)*(a:ℤ)*p+(d:ℤ)*(b:ℤ)*q=0):
   ∃k:ℤ,p-q=((a:ℤ)+b)*k:=by
  obtain ⟨k,hp,hq⟩:=(actual_pure_center_lattice ap bp dp cop p q).mp H
  refine ⟨k,?_⟩;rw [hp,hq];ring
#print axioms actual_trace_zero
#print axioms actual_relative_norm
#print axioms actual_cross_charge
#print axioms actual_D3_relative_inertia
#print axioms actual_pure_center_lattice
#print axioms pure_center_magnetic_gap
end AdS5CFT4.Moduli.RelativeU1
