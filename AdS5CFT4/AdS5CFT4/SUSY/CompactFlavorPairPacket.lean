import AdS5CFT4.SUSY.CompactFlavorPairDynamics
/-! Literal physical gauge singlet, center-free fixed-length and
one-loop energy packet preserved by both actual odd flavor charges.
This is a finite-color statement in the original polynomial space. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def FlavorPacket(N:ℕ)(l:ℝ)(e:ℂ)(v:Mix N):Prop:=
  (∀a b:Fin N,G a b v=0)∧ZB N v=0∧ZF N v=0∧
     flavorLength N v=(l:ℂ) • v∧H N v=e • v

theorem actual_packet_S {N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}(h:FlavorPacket N l e v):
    FlavorPacket N l e (S N v):=by
  rcases h with ⟨hg,hb,hf,hl,he⟩
  obtain ⟨g,b,f⟩:=S_preserves hg hb hf
  refine ⟨g,b,f,?_,?_⟩
  · have H:=LinearMap.congr_fun (flavorLength_S N) v
    change flavorLength N (S N v)=S N (flavorLength N v) at H
    rwa [hl,map_smul] at H
  · have K:=LinearMap.congr_fun (exact_S_H N).symm v
    change H N (S N v)=S N (H N v) at K
    rwa [he,map_smul] at K

theorem actual_packet_T {N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}(h:FlavorPacket N l e v):
    FlavorPacket N l e (flavorT N v):=by
  rcases h with ⟨hg,hb,hf,hl,he⟩
  obtain ⟨g,b,f⟩:=actual_flavor_T_physical hg hb hf
  refine ⟨g,b,f,?_,?_⟩
  · have K:=LinearMap.congr_fun (flavorLength_T N) v
    change flavorLength N (flavorT N v)=flavorT N (flavorLength N v) at K
    rwa [hl,map_smul] at K
  · have K:=LinearMap.congr_fun (actual_flavor_T_H N).symm v
    change H N (flavorT N v)=flavorT N (H N v) at K
    rwa [he,map_smul] at K

lemma flavor_packet_smul {N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (h:FlavorPacket N l e v)(z:ℂ):FlavorPacket N l e (z • v):=by
  rcases h with ⟨hg,hb,hf,hl,he⟩
  refine ⟨fun a b=>?_,?_,?_,?_,?_⟩
  · rw [map_smul,hg,smul_zero]
  · rw [map_smul,hb,smul_zero]
  · rw [map_smul,hf,smul_zero]
  · rw [map_smul,hl,smul_comm z (l:ℂ)]
  · rw [map_smul,he,smul_comm z e]

lemma actual_flavor_anti_read{N:ℕ}(v:Mix N):
    S N (flavorT N v)+flavorT N (S N v)=flavorLength N v:=
  LinearMap.congr_fun (actual_flavorST N) v

lemma actual_flavor_S_twice{N:ℕ}(v:Mix N):S N (S N v)=0:=
  LinearMap.congr_fun (actual_flavorS_sq N) v
lemma actual_flavor_T_twice{N:ℕ}(v:Mix N):flavorT N (flavorT N v)=0:=
  LinearMap.congr_fun (actual_flavorT_sq N) v

def Simage(N:ℕ)(l:ℝ)(v:Mix N):Mix N:=(l:ℂ)⁻¹ • S N (flavorT N v)
def Timage(N:ℕ)(l:ℝ)(v:Mix N):Mix N:=(l:ℂ)⁻¹ • flavorT N (S N v)

theorem actual_packet_split{N:ℕ}{l:ℝ}{e:ℂ}{v:Mix N}
    (h:FlavorPacket N l e v)(hl:0<l):
    v=Simage N l v+Timage N l v ∧
      FlavorPacket N l e (Simage N l v)∧FlavorPacket N l e (Timage N l v)∧
      S N (Simage N l v)=0∧flavorT N (Timage N l v)=0:=by
  refine ⟨?_,flavor_packet_smul (actual_packet_S (actual_packet_T h)) _,
      flavor_packet_smul (actual_packet_T (actual_packet_S h)) _,?_,?_⟩
  · unfold Simage Timage
    rw [←smul_add,actual_flavor_anti_read,h.2.2.2.1,smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne'),one_smul]
  · simp [Simage,actual_flavor_S_twice]
  · simp [Timage,actual_flavor_T_twice]

theorem actual_packet_split_orthogonal(N:ℕ)(l:ℝ)(v:Mix N):
    gram (Simage N l v) (Timage N l v)=0:=by
  unfold Simage Timage
  rw [gram_smul_left,gram_smul_right,actual_flavor_pair_adj N (flavorT N v) (flavorT N (S N v)),
    actual_flavor_T_twice]
  simp [gram]

#print axioms actual_packet_S
#print axioms actual_packet_T
#print axioms actual_packet_split
#print axioms actual_packet_split_orthogonal
end AdS5CFT4.SUSY.CompactMixed
