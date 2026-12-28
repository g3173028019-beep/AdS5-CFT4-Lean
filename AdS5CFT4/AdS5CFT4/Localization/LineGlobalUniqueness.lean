import AdS5CFT4.Localization.LineGlobalClassification
/-! # Uniqueness of the divisor and discrete theta residue
The pure electric subgroup is precisely kℤ modulo N, recovered
intrinsically from the full spectrum. Two prescribed theta labels
give the same global line spectrum iff their difference is a
multiple of k, not merely whenever one differs by a single k.
-/
open ZMod
namespace AdS5CFT4.Localization.LineGlobalUniqueness
open LineGlobalIdeal LineGlobalClassification
theorem pure_e {N k l:ℕ}(D:N=k*l)(K:0 < k)(L:0 < l)(p x:ℤ):
    e N x∈family N k l p↔(k:ℤ)∣x:=by
  rw [pair_family D K L p]
  have A:pairing (e N k) (e N x)=0:=by simp [pairing,e]
  have E:pairing (v N p l) (e N x)=((-((l:ℤ)*x):ℤ):ZMod N):=by
    simp [pairing,e,v]
  rw [E]
  refine ⟨fun H ↦?_,fun H ↦⟨A,?_⟩⟩
  · have G:= (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H.2
    rw [Int.dvd_neg,D,Nat.cast_mul,mul_comm (k:ℤ)] at G
    exact (mul_dvd_mul_iff_left (by exact_mod_cast L.ne' : (l:ℤ)≠0)).mp G
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    rw [Int.dvd_neg,D,Nat.cast_mul,mul_comm (k:ℤ)]
    exact (mul_dvd_mul_iff_left (by exact_mod_cast L.ne' : (l:ℤ)≠0)).mpr H
theorem divisor_unique {N k l k' l':ℕ}
    (D:N=k*l)(D':N=k'*l')(K:0 < k)(L:0 < l)(K':0 < k')(L':0 < l')
    {p q:ℤ}(E:family N k l p=family N k' l' q):k=k':=by
  have H:e N k∈family N k l p:=(pure_e D K L p k).2 (dvd_refl _)
  have H':e N k'∈family N k' l' q:=(pure_e D' K' L' q k').2 (dvd_refl _)
  rw [E] at H;rw [←E] at H'
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp ((pure_e D K L p k').1 H'))
    (Int.natCast_dvd_natCast.mp ((pure_e D' K' L' q k).1 H))
theorem theta_unique {N k l:ℕ}(D:N=k*l)(K:0 < k)(L:0 < l)(p q:ℤ):
    family N k l p=family N k l q↔(k:ℤ)∣p-q:=by
  constructor
  · intro E
    have V:v N q l∈family N k l q:=⟨0,1,by simp [generated,v]⟩
    rw [←E] at V
    have H:pairing (v N p l) (v N q l)=0:=((pair_family D K L p _).1 V).2
    have F:pairing (v N p l) (v N q l)=(((l:ℤ)*(p-q):ℤ):ZMod N):=by simp [pairing,v];ring
    rw [F] at H
    have G:((N:ℤ)∣(l:ℤ)*(p-q)):=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
    rw [D,Nat.cast_mul,mul_comm (k:ℤ)] at G
    exact (mul_dvd_mul_iff_left (by exact_mod_cast L.ne' : (l:ℤ)≠0)).mp G
  · rintro ⟨c,J⟩
    have P:p=q+(k:ℤ)*c:=by linarith only [J]
    ext w;constructor
    · rintro ⟨a,b,rfl⟩
      refine ⟨a+c*b,b,?_⟩
      ext <;>simp [P,generated,v] <;>ring
    · rintro ⟨a,b,rfl⟩
      refine ⟨a-c*b,b,?_⟩
      ext <;>simp [P,generated,v] <;>ring
#print axioms divisor_unique
#print axioms theta_unique
end AdS5CFT4.Localization.LineGlobalUniqueness
