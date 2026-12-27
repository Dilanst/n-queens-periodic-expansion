import ReinasMomentos.MallaPlanoMeta
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

open ReinasGanancia ReinasEstabilidad Set
open scoped Classical

theorem trozosProductoS {f g : ℝ → ℝ} (h : TrozosS f) (k : TrozosS g) :
    TrozosS (fun t => f t * g t) := by
  obtain ⟨B,C,U,hf,hC,hU⟩ := h
  obtain ⟨D,E,V,hg,hE,hV⟩ := k
  refine ⟨_,2^(1+1)*C*E,U ∪ V,productoSuave (p:=0) hf hg,by positivity,?_⟩
  intro u v hu hv hv' hc
  exact productoSuave (hU u v hu hv hv' (fun x hx => hc x (Finset.mem_union_left V hx)))
    (hV u v hu hv hv' (fun x hx => hc x (Finset.mem_union_right U hx)))

theorem trozosSeccionS {P : Perfil} (hf : Fisico P) (L : Seccion)
    (he : EnTablero centrosClase L) : TrozosS (densidad P L) := by
  obtain ⟨B,hB⟩ := cotaM hf
  obtain ⟨D,hD,adm⟩ := seccionesAdmisibles hf 1
  have h : ∀ z ∈ Icc (0:ℝ) 1, L.sx*z+L.tx ∈ Icc (0:ℝ) 1 ∧
      L.sy*z+L.ty ∈ Icc (0:ℝ) 1 := by
    simpa [EnTablero,centrosClase,Malla.iz,Malla.de] using he
  have slope (s t : ℝ) (g : ∀ z ∈ Icc (0:ℝ) 1, s*z+t ∈ Icc (0:ℝ) 1) : |s| ≤ 1 := by
    obtain ⟨h0,h1⟩ := g 0 ⟨le_rfl,zero_le_one⟩
    obtain ⟨k0,k1⟩ := g 1 ⟨zero_le_one,le_rfl⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have lip (s t : ℝ) (g : |s| ≤ 1) : Lip 0 1 1 (fun z => s*z+t) := by
    intro x _ y _
    rw [show s*y+t-(s*x+t) = s*(y-x) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right g (abs_nonneg _)
  have hx := slope _ _ (fun z hz => (h z hz).1)
  have hy := slope _ _ (fun z hz => (h z hz).2)
  refine ⟨B,precio 1 D (max 1 (2*1)),paredesM L,?_,?_,?_⟩
  · exact hB 0 1 _ _ (fun z hz => (h z hz).1) (fun z hz => (h z hz).2)
      (lip _ _ hx) (lip _ _ hy)
  · unfold precio
    dsimp only
    positivity
  intro u v ha hab hb hc
  have hs := Icc_subset_Icc ha hb
  have hu := limpiaM (L:=L) hab (fun z hz => (h z (hs hz)).1) (fun z hz => (h z (hs hz)).2) hc
  exact pesoFisico (adm hab hx hy hu)

theorem precioTrozosS {f : ℝ → ℝ} (h : TrozosS f) :
    ∃ t, Area 0 1 f t ∧ ErrorO 2 (fun n => centroS f n - t) := by
  obtain ⟨B,C,U,hf,hC,hU⟩ := h
  have hb := hf.1
  obtain ⟨G,_,hG⟩ := primitiva zero_le_one hb hf.2.2
  refine ⟨G 1 - G 0,primitivaArea hG ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩,
    C+U.card*B,0,by positivity,?_⟩
  intro n _ hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  let T := U.biUnion (dentroCeldaM n)
  have hnT : T.card ≤ U.card := by
    have hsol (x : ℝ) : (dentroCeldaM n x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨c,d⟩ := (Finset.mem_filter.mp hj).2
      have e : i.val < j.val + 1 := by
        exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp (a.trans d))
      have e' : j.val < i.val + 1 := by
        exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp (c.trans b))
      exact Fin.ext (by omega)
    simpa only [T,mul_one] using
      (Finset.card_biUnion_le_card_mul U (dentroCeldaM n) 1 (fun x _ => hsol x))
  let F := fun j : ℕ => G ((j:ℝ)/n)
  have tel : (∑ j : Fin n, (F (j.val+1) - F j.val)) = G 1 - G 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1) - F j),sum_range_sub]
    simp [F,div_self hp.ne']
  have bound (i : Fin n) :
      |f (medio i)/n - (F (i.val+1) - F i.val)| ≤
        C*(1/(n:ℝ))^3 + if i ∈ T then B*(1/(n:ℝ))^2 else 0 := by
    let u := (i.val:ℝ)/n
    let v := ((i.val:ℝ)+1)/n
    have hu : u ≤ medio i := div_le_div_of_nonneg_right (by linarith) hp.le
    have hv : medio i ≤ v := div_le_div_of_nonneg_right (by linarith) hp.le
    have he : v-u = 1/(n:ℝ) := by dsimp only [u,v];ring
    have hm : medio i = (u+v)/2 := by dsimp only [u,v,medio]; ring
    have hh : f (medio i)/n = (v-u)*f (medio i) := by rw [he]; ring
    obtain ⟨h0,h1⟩ := marCelda i
    simp only [F,Nat.cast_add,Nat.cast_one]
    rw [hh,← he]
    by_cases ht : i ∈ T
    · rw [if_pos ht]
      have hz := margenTrozo (m:=medio i) hG hb hf.2.2 h0 h1 ⟨hu,hv⟩
      apply hz.trans
      rw [show (v-u)*(B*(v-u)) = B*(v-u)^2 by ring]
      apply le_add_of_nonneg_left
      rw [he]; positivity
    rw [if_neg ht,add_zero]
    have sm := hU u v h0 (hu.trans hv) h1 (fun x hx h' => ht
      (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩))
    exact medioSuaveM hu hv hm (hG.recorte h0 h1) sm
  dsimp only [centroS]
  rw [← tel, sum_div, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ => bound i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  have eh : Finset.univ.filter (fun j => j ∈ T) = T := by ext; simp
  rw [eh,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  have htr : (T.card:ℝ) ≤ U.card := by exact_mod_cast hnT
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right htr
    (show 0 ≤ B*(1/(n:ℝ))^2 by positivity))).trans ?_
  exact le_of_eq (by field_simp;ring)

theorem planoS : LeyPlanoS := by
  classical
  intro P hP β s L a A hL ha f
  have flow : TrozosS f := by
    change TrozosS (fun x => a x * ∏ j ∈ s, densidad P (L j) x)
    clear f
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty,mul_one] using (show TrozosS a from
        ⟨A,A,∅,baseSuave ha,(baseSuave ha).1,fun u v hu _ hv _ => restringeSuave ha hu hv⟩)
    | @insert j s hj ih =>
      have h1 := ih (fun k hk => hL _ (mem_insert_of_mem hk))
      have h2 := trozosSeccionS hP (L j) (hL _ (mem_insert_self _ _))
      simpa only [prod_insert hj,mul_assoc,mul_comm,mul_left_comm] using trozosProductoS h1 h2
  obtain ⟨t,hA,h⟩ := precioTrozosS flow
  refine ⟨t,hA,h,?_⟩
  obtain ⟨C,N,_,hc⟩ := h
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (C/ε)
  refine ⟨max N K,?_⟩
  intro n hn hp
  have hr : (0:ℝ) < n := by exact_mod_cast hp
  rw [abs_mul,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left (hc n (le_of_max_le_left hn) hp) hr.le).trans
  have h' : C/ε ≤ (n:ℝ) := hK.le.trans (by exact_mod_cast (le_of_max_le_right hn))
  rw [show (n:ℝ)*(C/(n:ℝ)^2) = C/n by field_simp; ring]
  exact (div_le_iff₀ hr).mpr (by linarith only [(div_le_iff₀ he).mp h'])

end
end ReinasMomentos

