import AdS5CFT4.SUSY.USp8SU4Weights
/-! Laurent character of the actual maximal-supergravity USp8
primitive tensors at a determinant-one SU4 torus times the paired
U1. Identifying the displayed elementary characters with compact
SU4 irreducibles uses the standard tensor decompositions:
4⊗bar4=1+15, 6⊗bar4=4+bar20, 4⊗6=bar4+20,
bar4⊗bar4=6+bar10, 4⊗4=6+10, 6⊗6=1+15+20'.
The character calculation itself uses the literal trace on kernels
and no assumed irreducible dimensions. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
def suChar15(b:Fin 4→ℂ):ℂ:=c1 b*c3 b-1
def suChar20bar(b:Fin 4→ℂ):ℂ:=c2 b*c3 b-c1 b
def suChar20(b:Fin 4→ℂ):ℂ:=c1 b*c2 b-c3 b
def suChar10bar(b:Fin 4→ℂ):ℂ:=c3 b^2-c2 b
def suChar10(b:Fin 4→ℂ):ℂ:=c1 b^2-c2 b
def suChar20prime(b:Fin 4→ℂ):ℂ:=c2 b^2-c1 b*c3 b
theorem actual_SU4_27(t:ℂ)(ht:t≠0)(b:Fin 4→ℂ)(h:determinantOne b):
 LinearMap.trace ℂ (primitive 0) (primitiveTorus (paired t b) (paired_product t ht b h) 0)=
 t^2*c2 b+suChar15 b+(t⁻¹)^2*c2 b:=by
 rw [branch27]
 obtain ⟨P1,P2,P3,P4⟩:=paired_eplus t b
 obtain ⟨M1,M2,M3,M4⟩:=paired_eminus t b
 rw [P1,P2,M1,M2,dual_one b h,dual_two b h]
 unfold suChar15
 field_simp <;> ring
theorem actual_SU4_48(t:ℂ)(ht:t≠0)(b:Fin 4→ℂ)(h:determinantOne b):
 LinearMap.trace ℂ (primitive 1) (primitiveTorus (paired t b) (paired_product t ht b h) 1)=
 t^3*c3 b+t*suChar20bar b+t⁻¹*suChar20 b+(t⁻¹)^3*c1 b:=by
 rw [branch48]
 obtain ⟨P1,P2,P3,P4⟩:=paired_eplus t b
 obtain ⟨M1,M2,M3,M4⟩:=paired_eminus t b
 rw [P1,P2,P3,M1,M2,M3,dual_one b h,dual_two b h,dual_three b h]
 unfold suChar20bar suChar20
 field_simp <;> ring
theorem actual_SU4_42(t:ℂ)(ht:t≠0)(b:Fin 4→ℂ)(h:determinantOne b):
 LinearMap.trace ℂ (primitive 2) (primitiveTorus (paired t b) (paired_product t ht b h) 2)=
 t^4+t^2*suChar10bar b+suChar20prime b+(t⁻¹)^2*suChar10 b+(t⁻¹)^4:=by
 rw [branch42]
 obtain ⟨P1,P2,P3,P4⟩:=paired_eplus t b
 obtain ⟨M1,M2,M3,M4⟩:=paired_eminus t b
 have H:c4 b=1:=h
 have Hd:c4 (dualWeights b)=1:=dual_det b h
 rw [P1,P2,P3,P4,M1,M2,M3,M4,dual_one b h,dual_two b h,dual_three b h,H,Hd]
 unfold suChar10bar suChar20prime suChar10
 field_simp <;> ring
theorem unit_branches:
 c1 (fun _=>1)=4∧c2 (fun _=>1)=6∧c3 (fun _=>1)=4∧
 suChar15 (fun _=>1)=15∧suChar20 (fun _=>1)=20∧suChar20bar (fun _=>1)=20∧
 suChar10 (fun _=>1)=10∧suChar10bar (fun _=>1)=10∧suChar20prime (fun _=>1)=20:=by
 norm_num [c1,c2,c3,suChar15,suChar20,suChar20bar,suChar10,suChar10bar,suChar20prime]
#print axioms actual_SU4_27
#print axioms actual_SU4_48
#print axioms actual_SU4_42
#print axioms unit_branches
end AdS5CFT4.SUSY.USp8
