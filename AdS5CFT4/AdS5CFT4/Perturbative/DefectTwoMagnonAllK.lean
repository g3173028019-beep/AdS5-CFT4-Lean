import AdS5CFT4.Perturbative.DefectTwoMagnonRow

/-! Direct independent finite-matrix derivation of the
arbitrary-k two-magnon specialization of Buhl-Mortensen,
de Leeuw, Kristjansen, Zarembo 1512.02532 Eq.(1.5).
The physical CFT normalization is exactly the earlier
unit-propagator/cyclic tree convention. No recursion or
transfer operator eigenvalue supplied as an input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTwoMagnon
open Finset Complex
open AdS5CFT4.Localization.RankJumpNahm (t)

def treeTransferSum(k L:ℕ)(u:ℝ):ℝ:=∑i:Fin k,(t k i)^L/transferDen u (t k i)
def treeTransferFactor(k L:ℕ)(u:ℝ):ℝ:=u^2*(u^2+(k:ℝ)^2/4)*treeTransferSum k L u

theorem arbitrary_k_overlap(k J:ℕ)(u:ℝ)(U:u≠0)(P:zRap u^(J+1)=1):
    overlap k J (zRap u)=((J:ℂ)+2)*(u:ℂ)*((u:ℂ)-I/2)*
      ((u^2+(k:ℝ)^2/4)*treeTransferSum k (J+2) u:ℝ):=by
  rw [actual_edge_response k J u U P,row_reduce]
  have F:(∑i:Fin k,(t k i:ℂ)^(J+1)*(∑j:Fin k,(edgeResponse k u i j:ℂ)))=
      ((u^2+(k:ℝ)^2/4)/2*treeTransferSum k (J+2) u:ℝ):=by
    simp_rw [←ofReal_sum,actual_row_sum k u U]
    unfold treeTransferSum
    rw [mul_sum,ofReal_sum]
    apply sum_congr rfl
    intro i _
    push_cast
    rw [show J+2=J+1+1 by omega,pow_succ]
    ring
  rw [F]
  push_cast
  ring

theorem actual_tree_transfer(k m:ℕ)(u:ℝ)(U:u≠0)(P:zRap u^(2*m+1)=1):
    overlap k (2*m) (zRap u)=
      (((2:ℝ)^(2*m+1)*treeTransferFactor k (2*m+2) u:ℝ):ℂ)*overlap 2 (2*m) (zRap u):=by
  rw [arbitrary_k_overlap k (2*m) u U P,show overlap 2 (2*m) (zRap u)=_ from rapidity_readout m u U P]
  unfold treeTransferFactor
  push_cast
  have N:(u:ℂ)≠0:=ofReal_ne_zero.mpr U
  field_simp [N]
  have H:((2:ℂ)^(2*m+1))*((1/2:ℂ)^(2*m+1))=1:=by rw [←mul_pow];norm_num
  calc _=((2*(u:ℂ)-I)*((u:ℂ)^2*4+k^2)*(treeTransferSum k (2*m+2) u:ℂ))*
      ((2:ℂ)^(2*m+1)*(1/2:ℂ)^(2*m+1)):=by rw [H,mul_one]
       _=_:=by ring

theorem actual_normalized_transfer(k m:ℕ)(u lam:ℝ)(U:u≠0)(P:zRap u^(2*m+1)=1):
    physicalSquare k (2*m) lam (zRap u)=
      ((2:ℝ)^(2*m+1)*treeTransferFactor k (2*m+2) u)^2*physicalSquare 2 (2*m) lam (zRap u):=by
  unfold physicalSquare
  rw [actual_tree_transfer k m u U P,normSq_mul,normSq_ofReal]
  ring

theorem normalized_all_k(k m:ℕ)(u lam:ℝ)(U:u≠0)(P:zRap u^(2*m+1)=1):
    physicalSquare k (2*m) lam (zRap u)=
      (8*Real.pi^2/lam)^(2*m+2)*(u^2*(u^2+1/4)/(2*(m:ℝ)+1))*
        ((u^2+(k:ℝ)^2/4)*treeTransferSum k (2*m+2) u)^2:=by
  rw [actual_normalized_transfer k m u lam U P,normalized_k2 m u lam U P]
  unfold treeTransferFactor
  push_cast
  have G:((2:ℝ)^(2*m+1))^2*(1/4:ℝ)^(2*m+1)=1:=by
    rw [←pow_mul,show (2*m+1)*2=2*(2*m+1) by omega,pow_mul,←mul_pow]
    norm_num
  have N:((2*m:ℕ):ℝ)+1≠0:=by positivity
  calc
    _=(((2:ℝ)^(2*m+1))^2*(1/4:ℝ)^(2*m+1))*((8*Real.pi^2/lam)^(2*m+2)*(u^2*(u^2+1/4)/(2*(m:ℝ)+1))*
        ((u^2+(k:ℝ)^2/4)*treeTransferSum k (2*m+2) u)^2):=by
      field_simp [U,N]
    _=_:=by rw [G,one_mul]


theorem transfer_factor_pos(k m:ℕ)(K:2≤k)(u:ℝ)(U:u≠0):0<treeTransferFactor k (2*m+2) u:=by
  unfold treeTransferFactor treeTransferSum
  have Q(x:ℝ):0<transferDen u x:=by unfold transferDen;positivity [sq_pos_of_ne_zero U]
  have B:∀i:Fin k,0≤(t k i)^(2*m+2)/transferDen u (t k i):=by
    intro i
    rw [show 2*m+2=2*(m+1) by omega,pow_mul]
    positivity [Q (t k i)]
  let i0:Fin k:=⟨0,by omega⟩
  have T:0<t k i0:=by
    unfold t i0
    norm_num
    have C:(2:ℝ)≤k:=by exact_mod_cast K
    linarith
  have H:0<(t k i0)^(2*m+2)/transferDen u (t k i0):=div_pos (pow_pos T _) (Q _)
  have S:(t k i0)^(2*m+2)/transferDen u (t k i0)≤∑i:Fin k,(t k i)^(2*m+2)/transferDen u (t k i):=
    single_le_sum (fun i _=>B i) (mem_univ i0)
  exact mul_pos (mul_pos (sq_pos_of_ne_zero U) (by positivity [sq_pos_of_ne_zero U])) (H.trans_le S)

#print axioms arbitrary_k_overlap
#print axioms actual_normalized_transfer
#print axioms normalized_all_k
#print axioms transfer_factor_pos
end AdS5CFT4.Perturbative.DefectTwoMagnon
