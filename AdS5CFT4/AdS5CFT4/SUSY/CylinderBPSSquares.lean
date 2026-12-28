import AdS5CFT4.SUSY.CylinderBPSHamiltonian

/-! Exact finite-color nonnegative gap E−J in the selected
homogeneous scalar phase space. The R generator is the actual
two-plane infinitesimal SO(2) rotation of the six Hermitian
scalars. Four spectator fields and all noncommuting momenta
are controlled by the original nonnegative traces. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CylinderBPS
open Moduli
open Localization.CommutingCylinder (totalNorm commNorm volume3)

def rot {N:ℕ}(X:Scalars N):Scalars N:=Fin.cases (-X 1) (Fin.cases (X 0) (fun _=>0))
def rotate {N:ℕ}(θ:ℝ)(X:Scalars N):Scalars N:=
 Fin.cases (((Real.cos θ:ℂ) • X 0)-((Real.sin θ:ℂ) • X 1))
   (Fin.cases (((Real.sin θ:ℂ) • X 0)+((Real.cos θ:ℂ) • X 1)) (fun i=>X i.succ.succ))
lemma rot_zero {N:ℕ}(X:Scalars N):rot X 0= -X 1:=rfl
lemma rot_one {N:ℕ}(X:Scalars N):rot X 1=X 0:=rfl
lemma rot_other {N:ℕ}(X:Scalars N)(i:Fin 4):rot X i.succ.succ=0:=rfl
lemma rotate_zero {N:ℕ}(X:Scalars N):rotate 0 X=X:=by
 funext i
 refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i
 · simp [rotate]
 · change (Real.sin 0:ℂ) • X 0+(Real.cos 0:ℂ) • X 1=X 1
   simp
 · rfl
lemma rotate_read_re {N:ℕ}(X:Scalars N)(i:Fin 6)(a b:Fin N):
 HasDerivAt (fun θ:ℝ=>(rotate θ X i a b).re) (rot X i a b).re 0:=by
 refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i
 · change HasDerivAt (fun θ:ℝ=>((((Real.cos θ:ℂ) • X 0)-(Real.sin θ:ℂ) • X 1) a b).re) _ 0
   simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,rot_zero,Matrix.neg_apply,Complex.neg_re]
   have D:=((Real.hasDerivAt_cos (0:ℝ)).mul_const (X 0 a b).re).sub
     ((Real.hasDerivAt_sin (0:ℝ)).mul_const (X 1 a b).re)
   convert D using 1 <;> simp [rot] <;> rfl
 · change HasDerivAt (fun θ:ℝ=>((((Real.sin θ:ℂ) • X 0)+(Real.cos θ:ℂ) • X 1) a b).re) _ 0
   simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,rot_one]
   have D:=((Real.hasDerivAt_sin (0:ℝ)).mul_const (X 0 a b).re).add
     ((Real.hasDerivAt_cos (0:ℝ)).mul_const (X 1 a b).re)
   convert D using 1 <;> simp [rot] <;> rfl
 · change HasDerivAt (fun θ:ℝ=>(X k.succ.succ a b).re) 0 0
   exact hasDerivAt_const _ _
lemma rotate_read_im {N:ℕ}(X:Scalars N)(i:Fin 6)(a b:Fin N):
 HasDerivAt (fun θ:ℝ=>(rotate θ X i a b).im) (rot X i a b).im 0:=by
 refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i
 · change HasDerivAt (fun θ:ℝ=>((((Real.cos θ:ℂ) • X 0)-(Real.sin θ:ℂ) • X 1) a b).im) _ 0
   simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add,rot_zero,Matrix.neg_apply,Complex.neg_im]
   have D:=((Real.hasDerivAt_cos (0:ℝ)).mul_const (X 0 a b).im).sub
     ((Real.hasDerivAt_sin (0:ℝ)).mul_const (X 1 a b).im)
   convert D using 1 <;> simp [rot] <;> rfl
 · change HasDerivAt (fun θ:ℝ=>((((Real.sin θ:ℂ) • X 0)+(Real.cos θ:ℂ) • X 1) a b).im) _ 0
   simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add,rot_one]
   have D:=((Real.hasDerivAt_sin (0:ℝ)).mul_const (X 0 a b).im).add
     ((Real.hasDerivAt_cos (0:ℝ)).mul_const (X 1 a b).im)
   convert D using 1 <;> simp [rot] <;> rfl
 · change HasDerivAt (fun θ:ℝ=>(X k.succ.succ a b).im) 0 0
   exact hasDerivAt_const _ _

def spectator {N:ℕ}(X:Scalars N):ℝ:=∑i:Fin 4,frobeniusSq (X i.succ.succ)
def charge {N:ℕ}(X P:Scalars N):ℝ:=pairing P (rot X)
lemma norm_neg {N:ℕ}(A:Color N):frobeniusSq (-A)=frobeniusSq A:=by
 simp [frobeniusSq]
lemma norm_zero {N:ℕ}:frobeniusSq (0:Color N)=0:=by simp [frobeniusSq]
lemma total_split {N:ℕ}(X:Scalars N):totalNorm X=frobeniusSq (X 0)+frobeniusSq (X 1)+spectator X:=by
 unfold totalNorm spectator
 rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
 change frobeniusSq (X 0)+(frobeniusSq (X 1)+∑i:Fin 4,frobeniusSq (X i.succ.succ))=_
 ring
lemma norm_rot {N:ℕ}(X:Scalars N):totalNorm (rot X)=frobeniusSq (X 0)+frobeniusSq (X 1):=by
 rw [total_split,rot_zero,rot_one,norm_neg]
 unfold spectator
 simp [rot_other,norm_zero,add_comm]
theorem charge_actual {N:ℕ}(X P:Scalars N):charge X P=pair (X 0) (P 1)-pair (X 1) (P 0):=by
 unfold charge pairing
 rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
 change pair (P 0) (rot X 0)+(pair (P 1) (rot X 1)+∑i:Fin 4,pair (P i.succ.succ) (rot X i.succ.succ))=_
 simp only [rot_zero,rot_one,rot_other,pair_neg_right,pair_zero_right,Finset.sum_const_zero,add_zero,pair_symm (P 0),pair_symm (P 1),pair_neg_left]
 ring

theorem actual_gap {N:ℕ}(g:ℝ)(X P:Scalars N):
 energy g X P-charge X P=totalNorm (P-rot X)/2+spectator X/2+pot g X:=by
 unfold energy charge
 rw [total_sub,norm_rot,total_split X]
 ring
lemma spectator_nonneg {N:ℕ}(X:Scalars N):0≤spectator X:=Finset.sum_nonneg fun _ _=>frobeniusSq_nonneg _
lemma spectator_zero_iff {N:ℕ}(X:Scalars N):spectator X=0↔∀i:Fin 4,X i.succ.succ=0:=by
 unfold spectator
 constructor
 · intro h i
   exact (frobeniusSq_eq_zero _).mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>frobeniusSq_nonneg (X j.succ.succ))).mp h i (Finset.mem_univ _))
 · intro h;simp [h,norm_zero]
lemma pot_nonneg {N:ℕ}(g:ℝ)(X:Scalars N):0≤pot g X:=by
 unfold pot commNorm
 exact mul_nonneg (by have:=Localization.CommutingCylinder.volume3_pos;positivity)
  (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>frobeniusSq_nonneg _)
lemma pot_zero_iff {N:ℕ}{g:ℝ}(hg:g≠0){X:Scalars N}(hx:HermitianScalars X):
 pot g X=0↔∀i j,Commute (X i) (X j):=by
 unfold pot
 rw [mul_eq_zero,or_iff_right (by have:=Localization.CommutingCylinder.volume3_pos;positivity : g^2/(4*volume3)≠0)]
 have E:=scalarPotential_eq_HS 1 hx
 have F:(scalarPotential 1 X=0)↔commNorm X=0:=by
  rw [E]
  change (4*(1:ℝ)^2)⁻¹*commNorm X=0↔_
  rw [mul_eq_zero,or_iff_right (by norm_num)]
 exact F.symm.trans (scalarPotential_zero_iff (by norm_num: (1:ℝ)≠0) hx)

theorem energy_bound {N:ℕ}(g:ℝ)(X P:Scalars N):charge X P≤energy g X P:=by
 have E:=actual_gap g X P
 linarith [total_nonneg (P-rot X),spectator_nonneg X,pot_nonneg g X]
theorem exact_bps {N:ℕ}{g:ℝ}(hg:g≠0){X:Scalars N}(hx:HermitianScalars X)(P:Scalars N):
 energy g X P=charge X P↔P=rot X∧(∀i:Fin 4,X i.succ.succ=0)∧∀i j,Commute (X i) (X j):=by
 have E:=actual_gap g X P
 constructor
 · intro h
   have A:=total_nonneg (P-rot X)
   have B:=spectator_nonneg X
   have C:=pot_nonneg g X
   have A':totalNorm (P-rot X)=0:=by linarith
   have B':spectator X=0:=by linarith
   have C':pot g X=0:=by linarith
   exact ⟨sub_eq_zero.mp ((total_zero_iff _).mp A'),(spectator_zero_iff _).mp B',(pot_zero_iff hg hx).mp C'⟩
 · rintro ⟨rfl,B,C⟩
   rw [sub_self,(total_zero_iff _).mpr rfl,(spectator_zero_iff _).mpr B,(pot_zero_iff hg hx).mpr C] at E
   linarith
#print axioms rotate_read_re
#print axioms rotate_read_im
#print axioms charge_actual
#print axioms actual_gap
#print axioms exact_bps
end AdS5CFT4.SUSY.CylinderBPS
