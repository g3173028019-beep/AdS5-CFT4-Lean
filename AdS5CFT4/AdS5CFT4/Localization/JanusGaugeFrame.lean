import Mathlib
/-! # Actual finite-rank traceless Hermitian sphere Gaussian
Use the standard N² real Hermitian tangent coordinates with 1/√2
off-diagonal normalization, as in Protected's HermitianUnitaryFrame.
Reconstruct the actual trace-free Euclidean subspace independently
rather than recompile the complete old Wick-polynomial closure. -/
open Real MeasureTheory Finset Matrix
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.JanusGaugeFrame
abbrev V(N:ℕ):=EuclideanSpace ℝ (Fin N×Fin N)
def tr(N:ℕ):V N→ₗ[ℝ]ℝ where
  toFun x:=∑i:Fin N,x (i,i)
  map_add' x y:=by simp [Finset.sum_add_distrib]
  map_smul' a x:=by simp [Finset.mul_sum]
abbrev SU(N:ℕ):=LinearMap.ker (tr N)
theorem surj {N:ℕ}(H:0< N):Function.Surjective (tr N):=by
  intro z
  refine ⟨WithLp.toLp 2 (fun _ : Fin N×Fin N ↦ z/(N:ℝ)),?_⟩
  have P:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  change (∑_:Fin N,z/(N:ℝ))=z
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
theorem dimension {N:ℕ}(H:0< N):Module.finrank ℝ (SU N)=N^2-1:=by
  have E:=LinearMap.finrank_range_add_finrank_ker (tr N)
  rw [LinearMap.range_eq_top.mpr (surj H),finrank_top,Module.finrank_self,finrank_euclideanSpace,
      Fintype.card_prod,Fintype.card_fin] at E
  change Module.finrank ℝ (LinearMap.ker (tr N))=N^2-1
  rw [pow_two];omega
def s:ℂ:=((sqrt 2:ℝ):ℂ)⁻¹
theorem s2:s*s=1/2:=by
  have E:((sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast (sq_sqrt (by norm_num:0≤(2:ℝ)))
  unfold s;rw [←mul_inv,←sq,E];norm_num
def matrix {N:ℕ}(u:SU N):Matrix (Fin N) (Fin N) ℂ:=fun i j ↦
  if i=j then (u.val (i,i):ℂ) else if i<j then s*(u.val (i,j)+Complex.I*u.val (j,i))
  else s*(u.val (j,i)-Complex.I*u.val (i,j))
theorem hermitian {N:ℕ}(u:SU N):(matrix u).IsHermitian:=by
  ext i j
  rcases lt_trichotomy i j with H|H|H
  · simp [matrix,Matrix.conjTranspose_apply,Complex.star_def,s,H,H.ne,H.ne',H.not_gt,map_mul] <;>ring
  · subst j;simp [matrix,Matrix.conjTranspose_apply,Complex.star_def]
  · simp [matrix,Matrix.conjTranspose_apply,Complex.star_def,s,H,H.ne,H.ne',H.not_gt,map_mul] <;>ring
theorem traceless {N:ℕ}(u:SU N):(matrix u).trace=0:=by
  unfold Matrix.trace Matrix.diag
  simp only [matrix,ite_true,eq_self,←Complex.ofReal_sum]
  change ((tr N u.val:ℝ):ℂ)=0
  rw [show tr N u.val=0 from u.property,Complex.ofReal_zero]
theorem pair {N:ℕ}(u:SU N)(i j:Fin N):
    matrix u i j*matrix u j i+matrix u j i*matrix u i j=
       (u.val (i,j):ℂ)^2+(u.val (j,i):ℂ)^2:=by
  have S:s^2=1/2:=by rw [sq,s2]
  rcases lt_trichotomy i j with H|H|H
  · simp [matrix,H,H.ne,H.ne',H.not_gt];ring_nf;simp only [Complex.I_sq,S];ring
  · subst j;simp [matrix];ring
  · simp [matrix,H,H.ne,H.ne',H.not_gt];ring_nf;simp only [Complex.I_sq,S];ring
theorem trace_square {N:ℕ}(u:SU N):((matrix u)*(matrix u)).trace=(‖u‖^2:ℝ):=by
  have E:=sum_congr (rfl: (univ:Finset (Fin N))=univ) (fun i _ ↦sum_congr rfl (fun j (_:j∈(univ:Finset (Fin N))) ↦pair u i j))
  simp_rw [sum_add_distrib] at E
  rw [show (∑i:Fin N,∑j:Fin N,matrix u j i*matrix u i j)=(∑i:Fin N,∑j:Fin N,matrix u i j*matrix u j i) by exact Finset.sum_comm] at E
  rw [show (∑i:Fin N,∑j:Fin N,(u.val (j,i):ℂ)^2)=(∑i:Fin N,∑j:Fin N,(u.val (i,j):ℂ)^2) by exact Finset.sum_comm] at E
  unfold Matrix.trace Matrix.diag
  simp_rw [Matrix.mul_apply]
  change _=(((‖u.val‖^2):ℝ):ℂ)
  rw [EuclideanSpace.norm_eq,sq_sqrt (Finset.sum_nonneg (fun i _ ↦sq_nonneg _))]
  simp only [Real.norm_eq_abs,sq_abs,Complex.ofReal_sum,Complex.ofReal_pow,Fintype.sum_prod_type]
  linear_combination E/2
def Z(N:ℕ)(b:ℂ):ℂ:=∫u:SU N,Complex.exp (-b*((‖u‖^2:ℝ):ℂ))
theorem raw {N:ℕ}(b:ℂ):
    Z N b=∫u:SU N,Complex.exp (-b*((matrix u)*(matrix u)).trace):=by simp_rw [trace_square];rfl
theorem gaussian {N:ℕ}(N0:0< N){b:ℂ}(B:0< b.re):
    Z N b=(π/b)^(((N^2-1:ℕ):ℂ)/2):=by
  unfold Z
  simpa [dimension N0] using GaussianFourier.integral_cexp_neg_mul_sq_norm (V:=SU N) B
#print axioms traceless
#print axioms trace_square
#print axioms gaussian
end AdS5CFT4.Localization.JanusGaugeFrame
