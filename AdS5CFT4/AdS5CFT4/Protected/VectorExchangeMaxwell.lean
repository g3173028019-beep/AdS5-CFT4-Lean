import AdS5CFT4.Protected.VectorExchangeForms
/-! # A genuine conserved-current Maxwell exchange response, not a pole ansatz
For two distinct boundary insertions a,b the true BF legs are K₁².
The ordinary exterior derivative and five inverse-metric components give
−∇ᵐ(dA)ₘⱼ=K_b² ∇ⱼK_a²−K_a² ∇ⱼK_b². This is a single massless tree
gauge field with unit Maxwell kinetic normalization. Its gauged SO(6)
generator and IIB dynamics are separate inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real Filter
open scoped Topology

def current (a b:P) (p:P) (j:I):=K p b^2*fgrad (fun w=>K w a^2) p j-
  K p a^2*fgrad (fun w=>K w b^2) p j

lemma current_evaluated {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (j:I):
    current a b p j=2*(K p a*K p b)^2*(v p a j-v p b j):=by
  unfold current fgrad dir;rw [((kD hz ha j).fun_pow 2).deriv,((kD hz hb j).fun_pow 2).deriv]
  simp only [seg0];norm_num;field_simp [hz.ne'] <;> ring

private lemma traceH {p a:P} (hz:0<p 0) (ha:a 0=0) :
    (∑ i:I,dcov (grad a) p i i)= -3*K p a := by
  simp_rw [hess hz ha,del_self];rw [←Finset.mul_sum]
  have H:=gradient_unit hz ha
  unfold inner5 at H
  have E (i:I):2*v p a i*v p a i=2*(v p a i*v p a i):=by ring
  simp_rw [E,Finset.sum_sub_distrib,←Finset.mul_sum,H];norm_num;ring

private lemma crossH {p a b:P} (hz:0<p 0) (ha:a 0=0) (j:I):
    (∑ i:I,grad b p i*dcov (grad a) p i j)=K p a*K p b*
    (2*inner5 (v p a) (v p b)*v p a j-v p b j):=by
  have E (i:I):grad b p i*dcov (grad a) p i j=
      (K p a*K p b*(2*v p a j))*(v p a i*v p b i)-
      (if i=j then K p a*K p b*v p b j else 0):=by
    rw [hess hz ha];unfold grad del;by_cases h:i=j <;> simp [h] <;> ring
  simp_rw [E,Finset.sum_sub_distrib,←Finset.mul_sum];simp [inner5];ring

lemma div_wedge {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (d:Q a b≠0) (j:I):
    divergence (wedge a b) p j= -current a b p j:=by
  have C:inner5 (v p b) (v p a)=inner5 (v p a) (v p b):=by unfold inner5;apply Finset.sum_congr rfl;intro;intro;ring
  unfold divergence;simp_rw [wedgeD hz ha hb,←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [traceH hz hb,traceH hz ha,crossH hz ha,crossH hz hb,C,gradient_dot hz ha hb,current_evaluated hz ha hb]
  unfold grad;field_simp [d];ring

private lemma genuine {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k i j:I) :
    d2 (exterior (potential a b)) p k i j=d2 (wedge a b) p k i j:=by
  have C:∀ᶠ s in 𝓝 (0:ℝ),0<seg p k s 0:=(pD p k 0).continuousAt.eventually (by simpa using (lt_mem_nhds hz))
  have E:(fun s=>exterior (potential a b) (seg p k s) i j)=ᶠ[𝓝 0] fun s=>wedge a b (seg p k s) i j:=
    C.mono (fun s h=>field_strength h ha hb i j)
  unfold d2 dir;rw [E.deriv_eq];simp_rw [field_strength hz ha hb]

theorem sourced_Maxwell {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (d:Q a b≠0) (j:I):
    -divergence (exterior (potential a b)) p j=current a b p j:=by
  have H:=div_wedge hz ha hb d j
  unfold divergence at H ⊢;simp_rw [genuine hz ha hb];linarith

end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.sourced_Maxwell
