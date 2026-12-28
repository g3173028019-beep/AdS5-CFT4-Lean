import AdS5CFT4.SUSY.D3KSEWarpClifford
import AdS5CFT4.Moduli.D3WarpEinstein
import AdS5CFT4.SUSY.D3KSEWarpFrame
/-! Actual physical D3 F5 in the original Cartesian frame.
The independently checked fullFlux consists of six electric
vol_{0123a} with real coefficients 4exp(−A) A_a and magnetic
complements eps_a=−(−1)^a. Raising electric time index adds
one minus sign. No constant throat approximation. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Finset Dyon
open AdS5CFT4.SUSY.D3WarpKSE
def gammaProd:List (Fin 6)→M32
 | []=>1
 | a::l=>N a*gammaProd l
lemma gamma_append(l s:List (Fin 6)):gammaProd (l++s)=gammaProd l*gammaProd s:=by
 induction l with
 | nil=>simp [gammaProd]
 | cons a l ih=>simp [gammaProd,ih,mul_assoc]
lemma gamma_move(a:Fin 6)(l:List (Fin 6))(H:a∉l):
 N a*gammaProd l=(-1:ℂ)^l.length • (gammaProd l*N a):=by
 induction l with
 | nil=>simp [gammaProd]
 | cons b l ih=>
   have H1:a≠b:=fun E=>H (by simp [E])
   have H2:a∉l:=fun E=>H (by simp [E])
   simp only [List.length_cons,pow_succ,gammaProd]
   calc
    _=(N a*N b)*gammaProd l:=by rw [mul_assoc]
    _= -(N b*(N a*gammaProd l)):=by rw [N_anti a b H1,neg_mul,mul_assoc]
    _=_:=by rw [ih H2,mul_smul_comm,←mul_assoc,←neg_smul,mul_neg,mul_one]
def pre(a:Fin 6):List (Fin 6):=![[],[0],[0,1],[0,1,2],[0,1,2,3],[0,1,2,3,4]] a
def post(a:Fin 6):List (Fin 6):= ![[1,2,3,4,5],[2,3,4,5],[3,4,5],[4,5],[5],[]] a
def compGamma(a:Fin 6):M32:=gammaProd (pre a++post a)
lemma pre_mem(a:Fin 6):a∉pre a:=by fin_cases a <;>decide
lemma pre_len(a:Fin 6):(pre a).length=a.val:=by fin_cases a <;>rfl
lemma full_list(a:Fin 6):[0,1,2,3,4,5]=pre a++a::post a:=by fin_cases a <;>rfl
lemma B_word:B=gammaProd [0,1,2,3,4,5]:=by
 change Janus.B0=gammaProd [0,1,2,3,4,5]
 simp only [Janus.B0,Janus.X,Janus.Y,Janus.triple,gammaProd,N,nid,Janus.g]
 noncomm_ring
lemma comp_read(a:Fin 6):N a*B=(-1:ℂ)^a.val • compGamma a:=by
 rw [B_word,full_list a,gamma_append,gammaProd]
 calc
  _=(N a*gammaProd (pre a))*(N a*gammaProd (post a)):=by noncomm_ring
  _=(-1:ℂ)^(pre a).length • (gammaProd (pre a)*gammaProd (post a)):=by
   rw [gamma_move a _ (pre_mem a),smul_mul_assoc]
   rw [show gammaProd (pre a)*N a*(N a*gammaProd (post a))=
      gammaProd (pre a)*(N a*N a)*gammaProd (post a) by noncomm_ring,N_sq,mul_one]
  _=_:=by rw [pre_len,compGamma,gamma_append]
def sourceMagCoeff(a:Fin 6):ℂ:=((AdS5CFT4.Moduli.IIB.RR.Multi.eps a:ℤ):ℂ)
lemma source_eps(a:Fin 6):sourceMagCoeff a= -(-1:ℂ)^a.val:=by
 unfold sourceMagCoeff AdS5CFT4.Moduli.IIB.RR.Multi.eps
 norm_cast
lemma source_mag_read(a:Fin 6):sourceMagCoeff a • compGamma a= -(N a*B):=by
 rw [source_eps,neg_smul,comp_read]
def sourceOneSlash(a:Fin 6):M32:= -(W*N a)+sourceMagCoeff a • compGamma a
def physicalSlash(d:Fin 6→ℝ):M32:=∑a,(4*(d a:ℂ)) • sourceOneSlash a
lemma B_chirality:B= -(W*chirality):=by
 have H:=Janus.orientation
 change W*B=chirality at H
 calc
  _= -(W*(W*B)):=by rw [←mul_assoc,W_sq,neg_mul,one_mul,neg_neg]
  _=_:=by rw [H]
lemma sourceOne_reduce(a:Fin 6):sourceOneSlash a= -(W*N a)*(1-chirality):=by
 unfold sourceOneSlash
 rw [source_mag_read,B_chirality,mul_neg,neg_neg,←mul_assoc,←W_comm]
 noncomm_ring
theorem physical_RR_slash(d:Fin 6→ℝ):physicalSlash d=(-4:ℂ) • ((W*slash d)*(1-chirality)):=by
 unfold physicalSlash
 simp_rw [sourceOne_reduce,neg_mul,smul_neg,←neg_smul]
 unfold slash
 simp_rw [mul_sum,mul_smul_comm,sum_mul,smul_mul_assoc,Finset.smul_sum,smul_smul]
 apply Finset.sum_congr rfl
 intro a ha
 congr 1
 ring
theorem actual_frame_flux_coefficient(A:ℝ)(d:Fin 6→ℝ)(a:Fin 6):
 AdS5CFT4.Moduli.Multi.frameComponent A d a=4*hgrad A d a:=by
 unfold AdS5CFT4.Moduli.Multi.frameComponent hgrad
 ring
#print axioms comp_read
#print axioms source_mag_read
#print axioms physical_RR_slash
#print axioms actual_frame_flux_coefficient
end AdS5CFT4.SUSY.IIBSpin.WarpD3
