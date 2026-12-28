import AdS5CFT4.SUSY.PPWaveKSEClifford
/-! Actual two transverse four-plane volumes in the original
32-dimensional ten-gamma model. The source A orientation
includes the reflected first axis, matching the previous
independent Penrose F5 orientation. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon
def quad(a b c d:I10):M32:=gPair a b*gPair c d
lemma quad_move(a b c d z:I10)(hab:a≠b)(hcd:c≠d):
 quad a b c d*g10 z=(legSign c d z*legSign a b z) • (g10 z*quad a b c d):=by
 unfold quad
 rw [mul_assoc,pair_move hcd,mul_smul_comm,←mul_assoc,pair_move hab,smul_mul_assoc,smul_smul,mul_assoc]
lemma quad_square(a b c d:I10)(hab:a≠b)(hcd:c≠d)
 (ca:c≠a)(cb:c≠b)(da:d≠a)(db:d≠b)
 (sa:sig10 a=1)(sb:sig10 b=1)(sc:sig10 c=1)(sd:sig10 d=1):
 quad a b c d*quad a b c d=1:=by
 unfold quad
 calc
  _=gPair a b*(gPair c d*gPair a b)*gPair c d:=by noncomm_ring
  _=(gPair a b*gPair a b)*(gPair c d*gPair c d):=by rw [←pair_disjoint hab ca cb da db];noncomm_ring
  _=_:=by rw [gPair_sq hab,gPair_sq hcd,sa,sb,sc,sd];simp
def Avol:M32:= -(quad (aid 0) (aid 1) (aid 2) (aid 3))
def Svol:M32:=quad (sid 0) (sid 1) (sid 2) (sid 3)
lemma A_sq:Avol*Avol=1:=by
 unfold Avol
 rw [neg_mul,mul_neg,neg_neg]
 exact quad_square _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by norm_num [sig10,aid,sid]) (by norm_num [sig10,aid,sid]) (by norm_num [sig10,aid,sid]) (by norm_num [sig10,aid,sid])
lemma S_sq:Svol*Svol=1:=by
 unfold Svol
 exact quad_square _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by norm_num [sig10,aid,sid]) (by norm_num [sig10,aid,sid]) (by norm_num [sig10,aid,sid]) (by norm_num [sig10,aid,sid])
lemma A_move(z:I10): Avol*g10 z=(legSign (aid 2) (aid 3) z*legSign (aid 0) (aid 1) z) • (g10 z*Avol):=by
 unfold Avol
 rw [neg_mul,quad_move _ _ _ _ _ (by decide) (by decide),mul_neg,smul_neg]
lemma S_move(z:I10): Svol*g10 z=(legSign (sid 2) (sid 3) z*legSign (sid 0) (sid 1) z) • (g10 z*Svol):=
 quad_move _ _ _ _ _ (by decide) (by decide)
lemma A_on_A(i:Fin 4):Avol*Tr (Sum.inl i)= -(Tr (Sum.inl i)*Avol):=by
 unfold Tr
 rw [mul_smul_comm,smul_mul_assoc,A_move]
 have E:legSign (aid 2) (aid 3) (tid (Sum.inl i))*legSign (aid 0) (aid 1) (tid (Sum.inl i))=(-1:ℂ):=by
  fin_cases i <;>norm_num [legSign,aid,tid]
 rw [E,neg_one_smul,smul_neg]
lemma A_on_S(i:Fin 4):Avol*Tr (Sum.inr i)=Tr (Sum.inr i)*Avol:=by
 unfold Tr
 rw [mul_smul_comm,smul_mul_assoc,A_move]
 have E:legSign (aid 2) (aid 3) (tid (Sum.inr i))*legSign (aid 0) (aid 1) (tid (Sum.inr i))=(1:ℂ):=by
  fin_cases i <;>norm_num [legSign,aid,sid,tid]
 rw [E,one_smul]
lemma S_on_A(i:Fin 4):Svol*Tr (Sum.inl i)=Tr (Sum.inl i)*Svol:=by
 unfold Tr
 rw [mul_smul_comm,smul_mul_assoc,S_move]
 have E:legSign (sid 2) (sid 3) (tid (Sum.inl i))*legSign (sid 0) (sid 1) (tid (Sum.inl i))=(1:ℂ):=by
  fin_cases i <;>norm_num [legSign,aid,sid,tid]
 rw [E,one_smul]
lemma S_on_S(i:Fin 4):Svol*Tr (Sum.inr i)= -(Tr (Sum.inr i)*Svol):=by
 unfold Tr
 rw [mul_smul_comm,smul_mul_assoc,S_move]
 have E:legSign (sid 2) (sid 3) (tid (Sum.inr i))*legSign (sid 0) (sid 1) (tid (Sum.inr i))=(-1:ℂ):=by
  fin_cases i <;>norm_num [legSign,sid,tid]
 rw [E,neg_one_smul,smul_neg]
lemma A_plus:Avol*Lplus=Lplus*Avol:=by
 unfold Lplus
 rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,A_move,A_move]
 norm_num [legSign,aid]
lemma S_plus:Svol*Lplus=Lplus*Svol:=by
 unfold Lplus
 rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,S_move,S_move]
 norm_num [legSign,sid]
lemma A_actual:Avol=(Tr (Sum.inl 0)*Tr (Sum.inl 1))*(Tr (Sum.inl 2)*Tr (Sum.inl 3)):=by
 simp [Avol,quad,gPair,Tr,trSign,tid,neg_mul,mul_neg]
lemma S_actual:Svol=(Tr (Sum.inr 0)*Tr (Sum.inr 1))*(Tr (Sum.inr 2)*Tr (Sum.inr 3)):=by
 simp [Svol,quad,gPair,Tr,trSign,tid]
lemma AS:Avol*Svol=Svol*Avol:=by
 rw [S_actual]
 calc
  _=(((Avol*Tr (Sum.inr 0))*Tr (Sum.inr 1))*Tr (Sum.inr 2))*Tr (Sum.inr 3):=by noncomm_ring
  _=Tr (Sum.inr 0)*(Avol*Tr (Sum.inr 1))*Tr (Sum.inr 2)*Tr (Sum.inr 3):=by rw [A_on_S];noncomm_ring
  _=Tr (Sum.inr 0)*Tr (Sum.inr 1)*(Avol*Tr (Sum.inr 2))*Tr (Sum.inr 3):=by rw [A_on_S];noncomm_ring
  _=Tr (Sum.inr 0)*Tr (Sum.inr 1)*Tr (Sum.inr 2)*(Avol*Tr (Sum.inr 3)):=by rw [A_on_S];noncomm_ring
  _=_:=by rw [A_on_S];noncomm_ring
lemma quad_even(a b c d:I10):evenOp (quad a b c d):=by
 have H(i j:I10):evenOp (gPair i j):=by
  unfold evenOp gPair
  rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
 exact evenMul (H _ _) (H _ _)
lemma A_even:evenOp Avol:=by rw [Avol,←neg_one_smul ℂ];exact evenSmul _ (quad_even _ _ _ _)
lemma S_even:evenOp Svol:=quad_even _ _ _ _
#print axioms A_sq
#print axioms S_sq
#print axioms AS
#print axioms A_actual
#print axioms S_actual
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
