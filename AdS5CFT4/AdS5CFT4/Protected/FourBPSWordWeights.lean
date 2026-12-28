import AdS5CFT4.Protected.FourBPSSingletonWeights
/-! Literal summed Cartan operators on arbitrary finite singleton
words and their exact commutator with the original selected
graded supercharge. The fourth descendant thus has dimension 6
and R-weight (2,0,0,-2) independently of a character assignment. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open scoped TensorProduct

def totalDiag(n:ℕ)(d:Diag):WOp n:=wordEven n (diagOp d)
def weight{n:ℕ}(d:Diag)(p:WordOcc n):ℂ:=∑i:Fin n,diagEig d (p i)

lemma site_diag{n:ℕ}(d:Diag)(j:Fin n)(p:WordOcc n):
 site j (diagOp d) (wordBasis n p)=diagEig d (p j) • wordBasis n p:=by
 rw [wordBasis_read]
 unfold site
 rw [PiTensorProduct.map_tprod]
 have E:(fun i=>slotFamily j (diagOp d) i (basis (p i)))=
    Function.update (fun i=>basis (p i)) j (diagEig d (p j) • basis (p j)):=by
   funext i
   by_cases h:i=j
   · subst i;simp [siteFamily_here,diag_read]
   · simp [siteFamily_else i j _ h,h]
 rw [E,MultilinearMap.map_update_smul,Function.update_eq_self,RingHom.id_apply]

theorem actual_total_diag{n:ℕ}(d:Diag)(p:WordOcc n):
 totalDiag n d (wordBasis n p)=weight d p • wordBasis n p:=by
 unfold totalDiag wordEven weight
 simp only [LinearMap.sum_apply,site_diag,←sum_smul]

lemma actual_weight_move{n:ℕ}(d:Diag)(ch:Bool)(s:Fin 2)(j:Fin n)(p:WordOcc n)
 (h:qCoefficient ch (p j)≠0):weight d (move ch s j p)=weight d p+shiftWeight ch d:=by
 have E:weight d (move ch s j p)-weight d p=shiftWeight ch d:=by
   unfold weight
   rw [←sum_sub_distrib,sum_eq_single j]
   · rw [move,Function.update_self,original_singleton_weight_shift ch s (p j) d h,add_sub_cancel_left]
   · intro k _ H;simp [move,H]
   · simp
 linear_combination E

theorem original_diag_commutator{n:ℕ}(d:Diag)(ch:Bool)(s:Fin 2)(v:WordFock n):
 totalDiag n d (wordOdd n (activeQ ch s) v)=
 wordOdd n (activeQ ch s) (totalDiag n d v)+shiftWeight ch d • wordOdd n (activeQ ch s) v:=by
 have E:totalDiag n d * wordOdd n (activeQ ch s)=
   wordOdd n (activeQ ch s) * totalDiag n d+shiftWeight ch d • wordOdd n (activeQ ch s):=by
   apply (wordBasis n).ext
   intro p
   simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,actual_total_diag,
      original_word_basis,map_sum,map_smul,smul_sum,←sum_add_distrib,smul_smul]
   apply sum_congr rfl;intro j _
   change (siteCoeff j p ch*weight d (move ch s j p)) • wordBasis n (move ch s j p)=
    ((weight d p*siteCoeff j p ch) • wordBasis n (move ch s j p))+
    ((shiftWeight ch d*siteCoeff j p ch) • wordBasis n (move ch s j p))
   rw [←add_smul]
   by_cases h:qCoefficient ch (p j)=0
   · rw [site_coefficient_zero ch j p h]
     simp
   · rw [actual_weight_move d ch s j p h]
     congr 1;ring
 exact LinearMap.congr_fun E v

lemma diag_descendant{n:ℕ}(d:Diag)(ch:Bool)(s:Fin 2)(v:WordFock n)(w:ℂ)
 (h:totalDiag n d v=w • v):
 totalDiag n d (wordOdd n (activeQ ch s) v)=(w+shiftWeight ch d) • wordOdd n (activeQ ch s) v:=by
 rw [original_diag_commutator,h,map_smul,add_smul]

lemma primary_weight(d:Diag):totalDiag 4 d fourPrimary=(weight d p0) • fourPrimary:=
 actual_total_diag d p0

theorem fourQ_weight(d:Diag):
 totalDiag 4 d d4=(weight d p0+shiftWeight true d+shiftWeight true d+
   shiftWeight false d+shiftWeight false d) • d4:=
 diag_descendant d false 1 d3 _ (diag_descendant d false 0 d2 _ 
    (diag_descendant d true 1 d1 _ (diag_descendant d true 0 fourPrimary _ (primary_weight d))))

theorem actual_dimension_six:totalDiag 4 none d4=(6:ℂ) • d4:=by
 rw [fourQ_weight (none:Diag)]
 norm_num [weight,p0,zOcc,diagEig,dim,na,nb,shiftWeight,Fin.sum_univ_succ]
theorem actual_R_weight(a:Fin 4):
 totalDiag 4 (some a) d4=(if a=0 then (2:ℂ) else if a=3 then -2 else 0) • d4:=by
 rw [fourQ_weight (some a:Diag)]
 fin_cases a <;>norm_num [weight,p0,zOcc,diagEig,rEig,shiftWeight,Fin.sum_univ_succ]

#print axioms original_diag_commutator
#print axioms actual_dimension_six
#print axioms actual_R_weight
end AdS5CFT4.Protected.FourBPS
