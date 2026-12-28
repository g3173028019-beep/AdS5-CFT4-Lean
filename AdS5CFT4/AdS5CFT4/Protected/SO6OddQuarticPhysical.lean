import AdS5CFT4.Protected.SO6OddQuarticRows
import AdS5CFT4.Protected.SO6OddQuarticColor
import AdS5CFT4.Protected.SO6OddQuarticWick
import Mathlib.Algebra.MvPolynomial.Funext
noncomputable section
namespace AdS5CFT4.Protected.OddQuartic.Physical
open Matrix Finset MvPolynomial AdS5CFT4.Protected.OddQuartic AdS5CFT4.Protected.OddQuartic.Wick AdS5CFT4.Protected.TwentyKSource
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]{n:ℕ}
def gen(e:ι→M n)(a:ι):Matrix (Fin n) (Fin n) (P ι):=(MvPolynomial.C:ℂ→+*P ι).mapMatrix (e a)
def fieldZ(e:ι→M n)(s:F):Matrix (Fin n) (Fin n) (P ι):=∑a:ι,(X (s,a):P ι) • gen e a
def raw(e:ι→M n)(v:Q ι):ℂ:=(e v.1*e v.2.1*e v.2.2.1*e v.2.2.2).trace
def tailSwap(v:Q ι):Q ι:=(v.1,v.2.1,v.2.2.2,v.2.2.1)
def coeff(e:ι→M n)(v:Q ι):ℂ:=coefficient e v.1 v.2.1 v.2.2.1 v.2.2.2
def state(e:ι→M n)(s t u:F):P ι:=(fieldZ e s*fieldZ e s*fieldZ e t*fieldZ e u).trace-(fieldZ e s*fieldZ e s*fieldZ e u*fieldZ e t).trace
lemma gen_read(e:ι→M n)(a b c d:ι):(gen e a*gen e b*gen e c*gen e d).trace=C (raw e (a,b,c,d)):=by
 unfold gen raw;rw [←map_mul,←map_mul,←map_mul]
 change (((e a*e b*e c*e d).map (MvPolynomial.C:ℂ→+*P ι)).trace)=_
 rw [←AddMonoidHom.map_trace]
lemma rev_sum{R:Type*}[AddCommMonoid R](F:ι→ι→ι→ι→R):(∑a:ι,∑b:ι,∑c:ι,∑d:ι,F a b c d)=∑d:ι,∑c:ι,∑b:ι,∑a:ι,F a b c d:=by
 let p:(ι×ι×ι×ι)≃(ι×ι×ι×ι):=⟨fun v=>(v.2.2.2,v.2.2.1,v.2.1,v.1),fun v=>(v.2.2.2,v.2.2.1,v.2.1,v.1),by intro v;rcases v with ⟨a,b,c,d⟩;rfl,by intro v;rcases v with ⟨a,b,c,d⟩;rfl⟩
 have H:=Equiv.sum_comp p (fun v=>F v.1 v.2.1 v.2.2.1 v.2.2.2)
 simp only [Fintype.sum_prod_type,p] at H;exact H.symm
lemma literal_raw(e:ι→M n)(s t u:F):pkt s t u (raw e)=(fieldZ e s*fieldZ e s*fieldZ e t*fieldZ e u).trace:=by
 unfold pkt fieldZ
 simp only [Fintype.sum_prod_type,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,gen_read,m,atom,Finset.mul_sum]
 conv_rhs=>rw [rev_sum]
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;apply sum_congr rfl;intro c _;apply sum_congr rfl;intro d _;ring
lemma swapped_packet(e:ι→M n)(s t u:F):pkt s t u (fun v=>raw e (tailSwap v))=pkt s u t (raw e):=by
 unfold pkt; simp only [Fintype.sum_prod_type]
 apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;rw [sum_comm];apply sum_congr rfl;intro c _;apply sum_congr rfl;intro d _
 unfold tailSwap m atom;ring
lemma coeff_sub(e:ι→M n)(v:Q ι):coeff e v=raw e v-raw e (tailSwap v):=by simp [coeff,coefficient,raw,tailSwap,comm,mul_sub,Matrix.trace_sub,Matrix.mul_assoc]
theorem literal_odd(e:ι→M n)(s t u:F):pkt s t u (coeff e)=state e s t u:=by
 change pkt s t u (fun v=>coeff e v)=_
 simp_rw [coeff_sub];rw [state,←literal_raw e s t u,←literal_raw e s u t,←swapped_packet e s t u]
 simp [pkt,map_sub,sub_mul,Finset.sum_sub_distrib]
theorem actual_norm(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0)(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u):Gaussian.inner (state e s t u) (state e s t u)=2*D n*(D n-3):=by
 simp_rw [←literal_odd e s t u]
 rw [actual_packet_gram s t u hst hsu htu]
 simpa only [Fintype.sum_prod_type,coeff,Wick.flip] using actual_color_norm e G hn
theorem actual_orth(e:ι→M n)(s r t u:F)(hs:s≠r)(hst:s≠t)(hsu:s≠u):Gaussian.inner (state e s t u) (state e r t u)=0:=by rw [←literal_odd,←literal_odd,actual_packet_orth s r t u hs hst hsu]
theorem SU2_zero(e:ι→M 2)(G:Frame e)(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u):state e s t u=0:=by
 apply (Gaussian.inner_self_zero_iff _).mp;rw [actual_norm e G (by norm_num) s t u hst hsu htu];norm_num [D]
/-- Exact same raw tracefree evaluation as independently derived D₂. -/
def frame(e:ι→M n):AdS5CFT4.Perturbative.SO6.Gauss.Q (Fin n)→ₐ[ℂ]P ι:=aeval (fun q:AdS5CFT4.Perturbative.SO6.Gauss.Idx (Fin n)=>fieldZ e q.1 q.2.1 q.2.2)
lemma frame_field(e:ι→M n)(s:F):(frame e).toRingHom.mapMatrix (AdS5CFT4.Perturbative.SO6.Gauss.field s)=fieldZ e s:=by
 apply Matrix.ext;intro i j
 change (frame e) (X (s,i,j))=fieldZ e s i j
 unfold frame
 rw [aeval_X]
lemma traceless(e:ι→M n)(G:Frame e)(s:F):(fieldZ e s).trace=0:=by
 unfold fieldZ;rw [Matrix.trace_sum];apply sum_eq_zero;intro a _;rw [Matrix.trace_smul]
 unfold gen;change _ • (((e a).map MvPolynomial.C).trace)=_;rw [←AddMonoidHom.map_trace,G.traceless,map_zero,smul_zero]
lemma frame_word(e:ι→M n)(a b c d:F):frame e (AdS5CFT4.Protected.SixSinglet.fourWord a b c d)=(fieldZ e a*fieldZ e b*fieldZ e c*fieldZ e d).trace:=by
 unfold AdS5CFT4.Protected.SixSinglet.fourWord AdS5CFT4.Perturbative.SO6.Gauss.tr AdS5CFT4.Perturbative.SO6.Gauss.word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 rw [AddMonoidHom.map_trace];change ((frame e).toRingHom.mapMatrix (_*(_*(_*_)))).trace=_
 simp only [map_mul,frame_field,Matrix.mul_assoc]
lemma frame_state(e:ι→M n)(s t u:F):frame e (AdS5CFT4.Protected.SixSinglet.oddWord s t u)=state e s t u:=by simp [AdS5CFT4.Protected.SixSinglet.oddWord,frame_word,state]
lemma frame_total(e:ι→M n)(t u:F):frame e (AdS5CFT4.Protected.SixSinglet.oddTotal t u)=∑s:F,state e s t u:=by simp [AdS5CFT4.Protected.SixSinglet.oddTotal,map_sum,frame_state]
theorem actual_Hrow(e:ι→M n)(G:Frame e)(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u):frame e (AdS5CFT4.Protected.SixSinglet.fullVertex (AdS5CFT4.Protected.SixSinglet.oddWord s t u))=C (8*(n:ℂ))*state e s t u+C (n:ℂ)*(∑q:F,state e q t u):=by
 apply MvPolynomial.funext;intro x
 let ψ:AdS5CFT4.Perturbative.SO6.Gauss.Q (Fin n)→+*ℂ:=(eval x).comp (frame e).toRingHom
 have H(q:F):ψ (AdS5CFT4.Perturbative.SO6.Gauss.field q).trace=0:=by
   unfold ψ;rw [RingHom.comp_apply,AddMonoidHom.map_trace]
   change eval x (((frame e).toRingHom.mapMatrix (AdS5CFT4.Perturbative.SO6.Gauss.field q)).trace)=_
   rw [frame_field,traceless e G,map_zero]
 have E:=AdS5CFT4.Protected.SixSinglet.odd_row ψ H s t u hst hsu htu
 simpa [ψ,RingHom.comp_apply,frame_state,frame_total,map_add,map_mul,eval_C,Fintype.card_fin] using E
#print axioms literal_odd
#print axioms actual_norm
#print axioms actual_orth
#print axioms SU2_zero
#print axioms actual_Hrow
end AdS5CFT4.Protected.OddQuartic.Physical
