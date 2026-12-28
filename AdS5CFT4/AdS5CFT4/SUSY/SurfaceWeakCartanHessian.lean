import AdS5CFT4.SUSY.N4ScalarHeatHessian
/-! Actual easy spectator scalar colour Hessian of the
generic diagonal Gukov–Witten saddle, any finite colour N.
After factoring the original 1/r Weyl dimension, the two
real Hermitian background scalar entries are the rotated
Cartan pair b cosψ+g sinψ, g cosψ−b sinψ. We use b,g in
the explicit real-double-commutator convention of
Holguin–Kawai arXiv:2503.09944 Eq.6.20–6.30, with
background mass |Zij|²=(bi−bj)²+(gi−gj)².
The actual third scalar spectator has zero background.
No hard gauge/mixed mode or quantum dimension claim. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.SurfaceWeak
open AdS5CFT4.Gauge
open ScalarHeat
abbrev Color(N:ℕ):=Fin N→ℝ
def diagR {N:ℕ}(a:Color N):CMat N:=Matrix.diagonal fun i=>(a i:ℂ)
def pair1{N:ℕ}(b g:Color N)(ψ:ℝ):Color N:=fun i=>b i*cos ψ+g i*sin ψ
def pair2{N:ℕ}(b g:Color N)(ψ:ℝ):Color N:=fun i=>g i*cos ψ-b i*sin ψ
def delta{N:ℕ}(a:Color N)(i j:Fin N):ℝ:=a i-a j
def gapSq{N:ℕ}(b g:Color N)(i j:Fin N):ℝ:=delta b i j^2+delta g i j^2
def background{N:ℕ}(b g:Color N)(ψ r:ℝ):Fin 3→CMat N:=
 ![diagR (fun i=>pair1 b g ψ i/r),diagR (fun i=>pair2 b g ψ i/r),0]
def fluct{N:ℕ}(M:CMat N):Fin 3→CMat N:=![0,0,M]

lemma actual_color_comm {N:ℕ}(a:Color N)(M:CMat N)(i j:Fin N):
 bracket (diagR a) M i j=(delta a i j:ℂ)*M i j:=by
 unfold bracket diagR delta
 simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
 ring
lemma actual_double_comm {N:ℕ}(a:Color N)(M:CMat N)(i j:Fin N):
 bracket (diagR a) (bracket (diagR a) M) i j=(delta a i j:ℂ)^2*M i j:=by
 rw [actual_color_comm,actual_color_comm];ring
lemma diagonal_commute {N:ℕ}(a b:Color N):bracket (diagR a) (diagR b)=0:=by
 unfold bracket diagR
 rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,show
   (fun i:Fin N=>(a i:ℂ)*(b i:ℂ))=(fun i:Fin N=>(b i:ℂ)*(a i:ℂ)) by funext i;ring,sub_self]
lemma actual_curv_zero {N:ℕ}(b g:Color N)(ψ r:ℝ)(i j:Fin 3):curvB (background b g ψ r) i j=0:=by
 fin_cases i <;>fin_cases j <;>
 simp [curvB,background,diagR,bracket,Matrix.diagonal_mul_diagonal,mul_comm]
lemma rotated_gap {N:ℕ}(b g:Color N)(ψ:ℝ)(i j:Fin N):
 delta (pair1 b g ψ) i j^2+delta (pair2 b g ψ) i j^2=gapSq b g i j:=by
 unfold gapSq delta pair1 pair2
 linear_combination ((b i-b j)^2+(g i-g j)^2)*(cos_sq_add_sin_sq ψ)
lemma selected_gap {N:ℕ}(b g:Color N)(ψ r:ℝ)(rn:r≠0)(i j:Fin N):
 delta (fun i=>pair1 b g ψ i/r) i j^2+delta (fun i=>pair2 b g ψ i/r) i j^2=gapSq b g i j/r^2:=by
 have H:=rotated_gap b g ψ i j
 unfold gapSq delta pair1 pair2 at *
 field_simp [rn]
 linear_combination H
theorem actual_spectator_Hess {N:ℕ}(b g:Color N)(ψ r:ℝ)(rn:r≠0)(M:CMat N)(i j:Fin N):
 actualHessOp (background b g ψ r) (fluct M) 2 i j=
 ((gapSq b g i j/r^2:ℝ):ℂ)*M i j:=by
 unfold actualHessOp
 simp_rw [actual_curv_zero]
 simp only [bracket,zero_mul,mul_zero,sub_zero,Finset.sum_const_zero,smul_zero,add_zero]
 simp only [Fin.sum_univ_three,dB,fluct,background,Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.add_apply]
 change bracket (diagR _) (bracket (diagR _) M) i j+
   bracket (diagR _) (bracket (diagR _) M) i j+bracket 0 (bracket 0 M) i j=_
 rw [actual_double_comm,actual_double_comm]
 simp only [bracket,zero_mul,mul_zero,sub_self,Matrix.zero_apply,add_zero]
 rw [←add_mul]
 exact congrArg (fun z:ℂ=>z*M i j) (by exact_mod_cast selected_gap b g ψ r rn i j)
#print axioms actual_color_comm
#print axioms actual_spectator_Hess
end AdS5CFT4.SUSY.SurfaceWeak
