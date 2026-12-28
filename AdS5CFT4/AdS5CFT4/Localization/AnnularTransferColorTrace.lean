import AdS5CFT4.Localization.AnnularTransferColorHermite
import AdS5CFT4.Localization.AnnularTransferLowDegree
/-! Selected independent comparison to the true normalized Hermitian
color pair. The elementary coordinate frame here is the same real
Hermitian frame of SphereBridgeHermitian (historical closure too large
for fresh import). Recheck only the two raw trace identifications, not
its full chain action, then compare the measured covariances to the
Cartan transfer. No all-degree matrix–Cartan equivalence is inferred. -/
open Real MeasureTheory Matrix Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.AnnularTransfer.Color
open SphereGaussianPair (P)
open JointHermite (scale)
open SphereBridge (h)
abbrev CEdge(N:ℕ):=Fin N×Fin N

def cscale:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹
def mat {N:ℕ}(x:CEdge N→ℝ):Matrix (Fin N) (Fin N) ℂ:=fun i j=>
  if i=j then (x (i,j):ℂ) else if i<j then cscale*(x (i,j)+Complex.I*x (j,i))
  else cscale*(x (j,i)-Complex.I*x (i,j))

theorem cscale_sq:cscale*cscale=1/2:=by
  have H:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  unfold cscale; rw [←mul_inv,←sq,H];ring

theorem paired {N:ℕ}(x:CEdge N→ℝ)(i j:Fin N):
    mat x i j*mat x j i=(((x (i,j):ℂ)^2+(x (j,i):ℂ)^2)/2):=by
  rcases lt_trichotomy i j with H|H|H
  · simp [mat,H,H.ne,H.ne',H.not_gt]
    ring_nf;norm_num [Complex.I_sq]
    linear_combination ((x (i,j):ℂ)^2+(x (j,i):ℂ)^2)*cscale_sq
  · subst j;simp [mat];ring
  · simp [mat,H,H.ne,H.ne',H.not_gt]
    ring_nf;norm_num [Complex.I_sq]
    linear_combination ((x (i,j):ℂ)^2+(x (j,i):ℂ)^2)*cscale_sq

theorem trace_one {N:ℕ}(x:CEdge N→ℝ):
    (Matrix.trace (mat x)).re=∑i:Fin N,x (i,i):=by
  simp [Matrix.trace,Matrix.diag,mat]

theorem trace_two {N:ℕ}(x:CEdge N→ℝ):
    (Matrix.trace (mat x*mat x)).re=∑e:CEdge N,(x e)^2:=by
  have E:Matrix.trace (mat x*mat x)=∑e:CEdge N,(x e:ℂ)^2:=by
    change (∑i:Fin N,∑j:Fin N,mat x i j*mat x j i)=_
    simp_rw [paired,←sum_div]
    rw [Fintype.sum_prod_type]
    have E:(∑i:Fin N,∑j:Fin N,(x (j,i):ℂ)^2)=∑i:Fin N,∑j:Fin N,(x (i,j):ℂ)^2:=sum_comm
    simp_rw [sum_add_distrib]
    rw [E];ring
  rw [E]
  simp only [←Complex.ofReal_pow,←Complex.ofReal_sum,Complex.ofReal_re]

def diagSet(N:ℕ):Finset (CEdge N):=univ.image (fun i:Fin N=>(i,i))

theorem diag_card(N:ℕ):(diagSet N).card=N:=by
  unfold diagSet
  rw [card_image_of_injective _ (fun i j h=>congrArg Prod.fst h),card_univ,Fintype.card_fin]

theorem diag_sum(N:ℕ)(f:CEdge N→ℝ):(∑e∈diagSet N,f e)=∑i:Fin N,f (i,i):=by
  unfold diagSet
  exact sum_image (fun i _ j _ h=>congrArg Prod.fst h)

def coordR {N:ℕ}(r c:ℝ)(z:CEdge N→P):CEdge N→ℝ:=fun e=>r*(z e).1+c*(z e).2
def coordL {N:ℕ}(z:CEdge N→P):CEdge N→ℝ:=fun e=>(z e).1

def tr1 {N:ℕ}(x:CEdge N→ℝ):ℝ:=scale N*(Matrix.trace (mat x)).re
def tr2center {N:ℕ}(x:CEdge N→ℝ):ℝ:=(Matrix.trace (mat x*mat x)).re/N-N

theorem tr1_left(N:ℕ)(z:CEdge N→P):
    tr1 (coordL z)=scale N*readL (diagSet N) 1 z:=by
  unfold tr1 readL;rw [trace_one,diag_sum]
  simp [coordL,SphereBridge.h_one]
theorem tr1_right(N:ℕ)(r c:ℝ)(z:CEdge N→P):
    tr1 (coordR r c z)=scale N*readR (diagSet N) 1 r c z:=by
  unfold tr1 readR;rw [trace_one,diag_sum]
  simp [coordR,SphereBridge.h_one]
theorem tr2_left(N:ℕ)(N0:0<N)(z:CEdge N→P):
    tr2center (coordL z)=readL univ 2 z/N:=by
  unfold tr2center readL
  rw [trace_two]
  simp only [h_two,coordL,sum_sub_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp
theorem tr2_right(N:ℕ)(N0:0<N)(r c:ℝ)(z:CEdge N→P):
    tr2center (coordR r c z)=readR univ 2 r c z/N:=by
  unfold tr2center readR
  rw [trace_two]
  simp only [h_two,coordR,sum_sub_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp

theorem actual_color_one(N:ℕ)(N0:0<N)(r c:ℝ)(HR:r^2+c^2=1):
    (∫z:CEdge N→P,tr1 (coordL z)*tr1 (coordR r c z) ∂measure (CEdge N))=r:=by
  have E(a b:ℝ):scale N*a*(scale N*b)=(scale N)^2*(a*b):=by ring
  simp_rw [tr1_left,tr1_right,E]
  rw [integral_const_mul,measured_color _ 1 (by decide) r c HR,diag_card]
  unfold scale
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  simp
  field_simp

theorem actual_color_two(N:ℕ)(N0:0<N)(r c:ℝ)(HR:r^2+c^2=1):
    (∫z:CEdge N→P,tr2center (coordL z)*tr2center (coordR r c z) ∂measure (CEdge N))=2*r^2:=by
  simp_rw [tr2_left N N0,tr2_right N N0 r c,div_mul_div_comm]
  rw [integral_div,measured_color _ 2 (by decide) r c HR]
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.factorial_succ,Nat.factorial_zero,
    Nat.mul_one,Nat.cast_ofNat]
  field_simp <;> ring

theorem transfer_one_agrees(n:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    (∫z:CEdge (n+1)→P,tr1 (coordL z)*tr1 (coordR r c z) ∂measure (CEdge (n+1)))=
      crossMoment (n+1) 1 1 r c:=by
  rw [actual_color_one _ (by omega) r c HR,cross_one n r c HR R]

theorem transfer_two_agrees(n:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    (∫z:CEdge (n+2)→P,tr2center (coordL z)*tr2center (coordR r c z) ∂measure (CEdge (n+2)))=
      crossMoment (n+2) 2 2 r c:=by
  rw [actual_color_two _ (by omega) r c HR,cross_two n r c HR R]

#print axioms transfer_one_agrees
#print axioms transfer_two_agrees
end AdS5CFT4.Localization.AnnularTransfer.Color
