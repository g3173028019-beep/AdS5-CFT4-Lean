import AdS5CFT4.Moduli.CoulombThresholdColor
import AdS5CFT4.Moduli.CoulombStaticScalarCharge
/-! Actual selected massive transverse root with a soft Cartan displacement.
Both conjugate color entries are kept in the original six-matrix potential.
Canonical fields here use X_phys,ab=g*w, not a trace-operator rescaling. -/
noncomputable section
namespace AdS5CFT4.Moduli.SoftRoot
open Matrix Finset StaticForce
open scoped BigOperators ComplexConjugate Matrix

def rawRoot {N:ℕ}(a b:Fin N)(w:ℂ):Color N :=
 Matrix.single a b w+Matrix.single b a (conj w)

theorem rawRoot_H {N:ℕ}(a b:Fin N)(w:ℂ):(rawRoot a b w).IsHermitian:=by
 unfold Matrix.IsHermitian rawRoot
 rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single,Matrix.conjTranspose_single]
 simp [Complex.star_def,add_comm]

def heavy {N:ℕ}(g:ℝ)(a b:Fin N)(u:RealSix)(w:ℂ):Scalars N :=
 fun I=>((g*u I:ℝ):ℂ) • rawRoot a b w

theorem heavy_H {N:ℕ}(g:ℝ)(a b:Fin N)(u:RealSix)(w:ℂ):
 HermitianScalars (heavy g a b u w):=by
 intro I
 exact (rawRoot_H a b w).smul (by simp [IsSelfAdjoint])

theorem heavy_bracket {N:ℕ}(g:ℝ)(a b:Fin N)(u:RealSix)(w:ℂ)(I J:Fin 6):
 bracket (heavy g a b u w I) (heavy g a b u w J)=0:=by
 simp only [heavy,bracket,smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [mul_comm ((g*u I:ℝ):ℂ)]
 exact sub_self _

theorem rawRoot_entry {N:ℕ}{a b:Fin N}(ab:a≠b)(w:ℂ)(i j:Fin N):
 rawRoot a b w i j=if i=a ∧ j=b then w else if i=b ∧ j=a then conj w else 0:=by
 have H:(a=i ∧ b=j)↔(i=a ∧ j=b):=by rw [eq_comm (a:=a),eq_comm (a:=b)]
 have K:(b=i ∧ a=j)↔(i=b ∧ j=a):=by rw [eq_comm (a:=b),eq_comm (a:=a)]
 simp only [rawRoot,Matrix.add_apply,Matrix.single_apply,H,K]
 by_cases h:i=a ∧ j=b
 · obtain ⟨rfl,rfl⟩:=h
   simp [ab,ab.symm]
 · by_cases k:i=b ∧ j=a <;> simp [h,k,ab,ab.symm]

theorem heavy_norm {N:ℕ}(g:ℝ)(a b:Fin N)(u:RealSix)(w:ℂ)(i j:Fin N):
 rootNormSq (fun I=>heavy g a b u w I i j)=
 g^2*massSq u*Complex.normSq (rawRoot a b w i j):=by
 simp only [rootNormSq,heavy,Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,Complex.normSq_ofReal]
 unfold massSq
 rw [←sum_mul,mul_sum]
 congr 1
 apply sum_congr rfl
 intro I _
 ring

theorem heavy_long {N:ℕ}(g:ℝ)(a b:Fin N)(u:RealSix)(w:ℂ)(d:RealSix)(i j:Fin N):
 longitudinal d (fun I=>heavy g a b u w I i j)=
 (((g*dot d u:ℝ):ℂ) * rawRoot a b w i j):=by
 unfold longitudinal heavy dot
 push_cast
 simp only [Matrix.smul_apply,smul_eq_mul,mul_sum,sum_mul]
 apply sum_congr rfl
 intro I _
 ring

theorem potential_exact {N:ℕ}{g:ℝ}(hg:g≠0)(x:Positions N){a b:Fin N}(ab:a≠b)
 (u:RealSix)(U:massSq u=1)(orth:dot (displacement x a b) u=0)(w:ℂ):
 scalarPotential g (shiftedScalars x (heavy g a b u w) 1)=
 massSq (displacement x a b)*Complex.normSq w:=by
 rw [scalarPotential_shift_exact g x (heavy_H g a b u w)]
 have C:residualCoefficient g x (heavy g a b u w) 1=quadraticCoefficient g x (heavy g a b u w):=by
  simp [residualCoefficient,quadraticCoefficient,heavy_bracket]
 rw [one_pow,one_mul,C,quadraticCoefficient_roots]
 have R:displacement x b a=fun I=> -displacement x a b I:=by
  ext I;unfold displacement;ring
 have M:massSq (displacement x b a)=massSq (displacement x a b):=by
  simp [R,massSq]
 have O:dot (displacement x b a) u=0:=by
  rw [R]
  simp only [dot,neg_mul,sum_neg_distrib] at *
  rw [orth,neg_zero]
 let c:=2*(massSq (displacement x a b)*(g^2*Complex.normSq w))
 have W(i j:Fin N):wedgeSq (displacement x i j) (fun I=>heavy g a b u w I i j)=
   (if i=a ∧ j=b then c else 0)+(if i=b ∧ j=a then c else 0):=by
  rw [wedge_gram,heavy_norm,heavy_long,U,mul_one,rawRoot_entry ab]
  by_cases h:i=a ∧ j=b
  · obtain ⟨rfl,rfl⟩:=h
    simp [ab,orth,c]
  · by_cases k:i=b ∧ j=a
    · obtain ⟨rfl,rfl⟩:=k
      simp [ab,ab.symm,O,M,c,Complex.normSq_conj]
    · simp [h,k]
 simp_rw [W, sum_add_distrib]
 simp_rw [ite_and,sum_ite_irrel,sum_ite_eq',mem_univ,ite_true,sum_const_zero]
 simp
 dsimp [c]
 field_simp [hg] <;>ring

#print axioms potential_exact
end AdS5CFT4.Moduli.SoftRoot
