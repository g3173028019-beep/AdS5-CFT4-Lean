import AdS5CFT4.SUSY.RadialConformalMatrix

/-! Radial Hilbert-domain realization of the already
computed compact bosonic generators. The unitary physical
action and adjointness are inputs; all commutators in use
are the literal true matrix commutators. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialConformal
open Super Super.BPS SharedGrading
open scoped InnerProductSpace

inductive Gen
 | P (i j:Fin 2) | K (i j:Fin 2) | E | Z (s:Bool) | J (s:Bool) | L (s:Bool)
def mat:Gen→SMat
 | .P i j=>pmat i j
 | .K i j=>kmat i j
 | .E=>energy
 | .Z s=>Super.Gap.spin s
 | .J s=>Super.Gap.jp s
 | .L s=>Super.Gap.jm s

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
structure Rep(V:Type*)[NormedAddCommGroup V][InnerProductSpace ℂ V] where
 op:SMat→ₗ[ℂ]Module.End ℂ V
 law:∀a b:Gen,op (superBracket false false (mat a) (mat b))=
  superBracket false false (op (mat a)) (op (mat b))
 adjP:∀i j:Fin 2,∀v w:V,inner ℂ (op (pmat i j) v) w=inner ℂ v (op (kmat i j) w)
 adjL:∀s:Bool,∀v w:V,inner ℂ (op (Super.Gap.jm s) v) w=inner ℂ v (op (Super.Gap.jp s) w)

variable (R:Rep V)
def P(i j:Fin 2):Module.End ℂ V:=R.op (pmat i j)
def K(i j:Fin 2):Module.End ℂ V:=R.op (kmat i j)
def Eop:Module.End ℂ V:=R.op energy
def Z(s:Bool):Module.End ℂ V:=R.op (Super.Gap.spin s)
def J(s:Bool):Module.End ℂ V:=R.op (Super.Gap.jp s)
def L(s:Bool):Module.End ℂ V:=R.op (Super.Gap.jm s)
def H(i j:Fin 2):Module.End ℂ V:=R.op (Hpair i j)

lemma evalLaw(a b:Gen)(w:V):
 R.op (superBracket false false (mat a) (mat b)) w=
 R.op (mat a) (R.op (mat b) w)-R.op (mat b) (R.op (mat a) w):=by
 simpa [superBracket,Module.End.mul_apply] using congrArg (fun A:Module.End ℂ V=>A w) (R.law a b)

lemma KP(i j a b:Fin 2)(w:V):
 K R i j (P R a b w)-P R a b (K R i j w)=
 if i=a then
  if j=b then H R i j w else if j=0 then L R true w else J R true w
 else if j=b then if i=0 then L R false w else J R false w else 0:=by
 have E:=evalLaw R (.K i j) (.P a b) w
 rw [mat,mat,kp_bracket] at E
 fin_cases i <;>fin_cases j <;>fin_cases a <;>fin_cases b <;>
 simpa [KPterm,H,J,L,K,P] using E.symm

lemma KL(s:Bool)(i j:Fin 2)(w:V):
 K R i j (L R s w)-L R s (K R i j w)=
 if s then (if j=1 then K R i 0 w else 0) else (if i=1 then K R 0 j w else 0):=by
 have E:=evalLaw R (.K i j) (.L s) w
 rw [mat,mat,k_least] at E
 cases s <;>fin_cases i <;>fin_cases j <;>simpa [K,L] using E.symm

lemma JP(s:Bool)(i j:Fin 2)(w:V):
 J R s (P R i j w)-P R i j (J R s w)=
 if s then (if j=1 then P R i 0 w else 0) else (if i=1 then P R 0 j w else 0):=by
 have E:=evalLaw R (.J s) (.P i j) w
 rw [mat,mat,p_spin_raise] at E
 cases s <;>fin_cases i <;>fin_cases j <;>simpa [J,P] using E.symm

lemma EL(s:Bool)(w:V):Eop R (L R s w)=L R s (Eop R w):=by
 apply sub_eq_zero.mp
 simpa [mat,energy_L,Eop,L] using (evalLaw R .E (.L s) w).symm
lemma ZL(s t:Bool)(w:V):
 Z R s (L R t w)-L R t (Z R s w)=if s=t then -L R t w else 0:=by
 have E:=evalLaw R (.Z s) (.L t) w
 cases s <;>cases t <;>simpa [mat,spin_L,Z,L] using E.symm
lemma JL(s:Bool)(w:V):J R s (L R s w)-L R s (J R s w)=(2:ℂ) • Z R s w:=by
 simpa [mat,JL_same,J,L,Z] using (evalLaw R (.J s) (.L s) w).symm
lemma JotherL(s:Bool)(w:V):J R s (L R (!s) w)=L R (!s) (J R s w):=by
 apply sub_eq_zero.mp
 simpa [mat,JL_other,J,L] using (evalLaw R (.J s) (.L (!s)) w).symm
lemma LL(w:V):L R false (L R true w)=L R true (L R false w):=by
 apply sub_eq_zero.mp
 simpa [mat,two_L_comm,L] using (evalLaw R (.L false) (.L true) w).symm
lemma EP(i j:Fin 2)(w:V):
 Eop R (P R i j w)-P R i j (Eop R w)=P R i j w:=by
 simpa [mat,energy_P,Eop,P] using (evalLaw R .E (.P i j) w).symm

structure WeightVec(w:V)(d e f:ℝ):Prop where
 en:Eop R w=(d:ℂ) • w
 east:Z R false w=(e:ℂ) • w
 west:Z R true w=(f:ℂ) • w
 lower:∀i j,K R i j w=0
structure Primary(w:V)(d e f:ℝ):Prop extends WeightVec R w d e f where
 upper:∀s,J R s w=0

variable {R}{w:V}{d e f:ℝ}
lemma H_read(h:WeightVec R w d e f)(i j:Fin 2):
 H R i j w=(((d+(if i=0 then e else -e)+(if j=0 then f else -f)):ℝ):ℂ) • w:=by
 unfold H Hpair
 simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
 change Eop R w+sgn i • Z R false w+sgn j • Z R true w=_
 rw [h.en,h.east,h.west]
 fin_cases i <;>fin_cases j <;>norm_num [sgn] <;>push_cast <;>module

lemma lower_K(h:WeightVec R w d e f)(s:Bool)(i j:Fin 2):K R i j (L R s w)=0:=by
 have E:=KL R s i j w
 simpa [h.lower] using E

lemma weight_L(h:WeightVec R w d e f)(s:Bool):
 WeightVec R (L R s w) d (e-(if s then 0 else 1)) (f-(if s then 1 else 0)):=by
 constructor
 · rw [EL,h.en,map_smul]
 · have A:=ZL R false s w
   rw [h.east,map_smul] at A
   cases s <;>simp at A ⊢
   · rw [sub_eq_iff_eq_add.mp A];push_cast;module
   · exact sub_eq_zero.mp A
 · have A:=ZL R true s w
   rw [h.west,map_smul] at A
   cases s <;>simp at A ⊢
   · exact sub_eq_zero.mp A
   · rw [sub_eq_iff_eq_add.mp A];push_cast;module
 · exact lower_K h s

lemma KP_on_weight(h:WeightVec R w d e f)(i j a b:Fin 2):
 K R i j (P R a b w)=
 if i=a then
  if j=b then H R i j w else if j=0 then L R true w else J R true w
 else if j=b then if i=0 then L R false w else J R false w else 0:=by
 simpa [h.lower] using KP R i j a b w

lemma J_east_L(p:Primary R w d e f):J R false (L R false w)=((2*e:ℝ):ℂ) • w:=by
 have E:=JL R false w
 rw [p.upper,map_zero,sub_zero,p.east] at E
 rw [E];push_cast;module
lemma J_west_L(p:Primary R w d e f):J R true (L R true w)=((2*f:ℝ):ℂ) • w:=by
 have E:=JL R true w
 rw [p.upper,map_zero,sub_zero,p.west] at E
 rw [E];push_cast;module
lemma J_east_otherL(p:Primary R w d e f):J R false (L R true w)=0:=by
 rw [show J R false (L R true w)=L R true (J R false w) from JotherL R false w,p.upper,map_zero]
lemma J_west_otherL(p:Primary R w d e f):J R true (L R false w)=0:=by
 rw [show J R true (L R false w)=L R false (J R true w) from JotherL R true w,p.upper,map_zero]

#print axioms KP
#print axioms KL
#print axioms weight_L
#print axioms H_read
#print axioms J_east_L
end AdS5CFT4.SUSY.RadialConformal
