import AdS5CFT4.SUSY.CompactFlavorPairPacket
/-! At every positive total length the actual two closed halves
of the physical finite-color H packet have inverse measured Gram
isometries. This is an actual doublet pairing of anomalous energies. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def flavorScale(l:ℝ):ℂ:=((1/Real.sqrt l:ℝ):ℂ)
def Spartner(N:ℕ)(l:ℝ)(v:Mix N):Mix N:=flavorScale l • S N v
def Tpartner(N:ℕ)(l:ℝ)(v:Mix N):Mix N:=flavorScale l • flavorT N v

lemma flavorScale_real(l:ℝ):star (flavorScale l)=flavorScale l:=by
  unfold flavorScale; simp [Complex.star_def]

lemma flavorScale_square_length{l:ℝ}(hl:0<l):flavorScale l*flavorScale l*(l:ℂ)=1:=by
  have hs:Real.sqrt l≠0:=(Real.sqrt_pos.2 hl).ne'
  have H:(1/Real.sqrt l)*(1/Real.sqrt l)*l=1:=by
    field_simp
    nlinarith [Real.sq_sqrt hl.le]
  unfold flavorScale
  exact_mod_cast H

lemma flavor_ST_closed{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (h:FlavorPacket N l e v)(hv:S N v=0):S N (flavorT N v)=(l:ℂ) • v:=by
  have K:=actual_flavor_anti_read v
  rwa [hv,map_zero,add_zero,h.2.2.2.1] at K
lemma flavor_TS_closed{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (h:FlavorPacket N l e v)(hv:flavorT N v=0):flavorT N (S N v)=(l:ℂ) • v:=by
  have K:=actual_flavor_anti_read v
  rwa [hv,map_zero,zero_add,h.2.2.2.1] at K

theorem actual_Tpartner_physical{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}(h:FlavorPacket N l e v):
    FlavorPacket N l e (Tpartner N l v)∧flavorT N (Tpartner N l v)=0:=by
  exact ⟨flavor_packet_smul (actual_packet_T h) _,by simp [Tpartner,actual_flavor_T_twice]⟩

theorem actual_Spartner_physical{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}(h:FlavorPacket N l e v):
    FlavorPacket N l e (Spartner N l v)∧S N (Spartner N l v)=0:=by
  exact ⟨flavor_packet_smul (actual_packet_S h) _,by simp [Spartner,actual_flavor_S_twice]⟩

theorem actual_Tpartner_gram{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (u:Mix N)(h:FlavorPacket N l e v)(hl:0<l)(hv:S N v=0):
    gram (Tpartner N l u) (Tpartner N l v)=gram u v:=by
  unfold Tpartner
  rw [gram_smul_left,gram_smul_right,flavorScale_real,
    Adj_symm (actual_flavor_pair_adj N) u (flavorT N v),
    flavor_ST_closed h hv,gram_smul_right]
  rw [←mul_assoc,←mul_assoc,flavorScale_square_length hl,one_mul]

theorem actual_Spartner_gram{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (u:Mix N)(h:FlavorPacket N l e v)(hl:0<l)(hv:flavorT N v=0):
    gram (Spartner N l u) (Spartner N l v)=gram u v:=by
  unfold Spartner
  rw [gram_smul_left,gram_smul_right,flavorScale_real,
    actual_flavor_pair_adj N u (S N v),flavor_TS_closed h hv,gram_smul_right]
  rw [←mul_assoc,←mul_assoc,flavorScale_square_length hl,one_mul]

theorem actual_STpartner_inverse{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (h:FlavorPacket N l e v)(hl:0<l)(hv:S N v=0):
    Spartner N l (Tpartner N l v)=v:=by
  unfold Spartner Tpartner
  rw [map_smul,smul_smul,flavor_ST_closed h hv,smul_smul,
    flavorScale_square_length hl,one_smul]

theorem actual_TSpartner_inverse{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (h:FlavorPacket N l e v)(hl:0<l)(hv:flavorT N v=0):
    Tpartner N l (Spartner N l v)=v:=by
  unfold Spartner Tpartner
  rw [map_smul,smul_smul,flavor_TS_closed h hv,smul_smul,
    flavorScale_square_length hl,one_smul]

/-- Every nonzero S-closed physical eigenstate at positive length
has an actual nonzero partner, not an index-counted candidate. -/
theorem actual_nonzero_H_partner{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (h:FlavorPacket N l e v)(hl:0<l)(hv:S N v=0)(hn:v≠0):
    ∃w:Mix N,w≠0∧FlavorPacket N l e w∧flavorT N w=0∧
      gram w w=gram v v∧Spartner N l w=v:=by
  refine ⟨Tpartner N l v,?_,(actual_Tpartner_physical h).1,
      (actual_Tpartner_physical h).2,actual_Tpartner_gram v h hl hv,
      actual_STpartner_inverse h hl hv⟩
  intro h0
  have K:=actual_STpartner_inverse h hl hv
  rw [h0] at K
  simp [Spartner] at K
  exact hn K.symm

#print axioms actual_Tpartner_gram
#print axioms actual_Spartner_gram
#print axioms actual_STpartner_inverse
#print axioms actual_TSpartner_inverse
#print axioms actual_nonzero_H_partner
end AdS5CFT4.SUSY.CompactMixed
