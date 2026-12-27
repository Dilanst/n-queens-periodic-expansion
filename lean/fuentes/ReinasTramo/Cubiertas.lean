import ReinasTramo.Inventario
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n}

/-- Se conserva una casilla por fila restante y una vacante por línea
oblicua libre que la terminación no utiliza. -/
def cubreS (I : Finset (Fin n)) (x : OrdenFila n) (S : Finset ℕ) : Prop :=
  (∃ i ∈ Iᶜ, S = cuatro i (x i)) ∨
    (∃ l : ℕ, S = {l} ∧ ∀ i : Fin n, l ∉ cuatro i (x i))

def cubiertaX (L : Finset ℕ) (I : Finset (Fin n)) (x : OrdenFila n) : Finset (Ind n L) :=
  univ.filter (fun a => cubreS I x (enumera (atomos n L) a))

theorem filaPorLinea {x : OrdenFila n} (h : ReinasExistencia.Legal x)
    {i j : Fin n} {l : ℕ} (hi : l ∈ cuatro i (x i)) (hj : l ∈ cuatro j (x j)) : i = j := by
  rcases tipoComun (mem_inter.mpr ⟨hi,hj⟩) with ⟨_,he⟩|⟨_,he⟩|⟨_,he⟩|⟨_,he⟩
  · exact Fin.ext he
  · exact x.injective (Fin.ext he)
  · by_contra hn
    apply h i j hn
    simp only [distancia,idD] at *
    omega
  · by_contra hn
    apply h i j hn
    simp only [distancia,idA] at *
    omega

theorem elegidaUnica {x : OrdenFila n} (h : ReinasExistencia.Legal x)
    {I : Finset (Fin n)} {S T : Finset ℕ} (hs : cubreS I x S) (ht : cubreS I x T)
    {l : ℕ} (hls : l ∈ S) (hlt : l ∈ T) : S = T := by
  rcases hs with ⟨i,_,rfl⟩|⟨i,rfl,hi⟩ <;>
    rcases ht with ⟨j,_,rfl⟩|⟨j,rfl,hj⟩
  · rw [filaPorLinea h hls hlt]
  · rw [mem_singleton] at hlt
    exact (hj i (hlt ▸ hls)).elim
  · rw [mem_singleton] at hls
    exact (hi j (hls ▸ hlt)).elim
  · rw [mem_singleton] at hls hlt
    rw [← hls,← hlt]

theorem huecoDeFila {x : OrdenFila n} (h : ReinasExistencia.Legal x)
    (hf : ∀ i ∈ filasRuta π t, x i = z i) {i : Fin n} (hi : i ∈ (filasRuta π t)ᶜ) :
    ∃ a ∈ cubiertaX (vivas π t z) (filasRuta π t) x,
      enumera (atomos n (vivas π t z)) a = cuatro i (x i) := by
  have hm : cuatro i (x i) ⊆ vivas π t z := by
    intro l hl
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr ?_,?_⟩,restaCero _ _ hl⟩
    · simp only [cuatro,mem_insert,mem_singleton] at hl
      omega
    intro hc
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp hc
    rw [← hf j hj] at he
    exact mem_compl.mp hi ((filaPorLinea h hl he).symm ▸ hj)
  obtain ⟨a,ha⟩ := enum_ex ((ReinasTrayecto.celda _ _).mpr hm)
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨i,hi,ha⟩⟩,ha⟩

theorem cubiertaUno {x : OrdenFila n} (h : ReinasExistencia.Legal x)
    (hf : ∀ i ∈ filasRuta π t, x i = z i) (j : Fin (vivas π t z).card) :
    ((cubiertaX (vivas π t z) (filasRuta π t) x).filter
      (fun a => j ∈ inc n (vivas π t z) a)).card = 1 := by
  let L := vivas π t z
  let l := enumera L j
  have hl : l ∈ vivas π t z := enum_mem _ _
  have ex : ∃ a ∈ cubiertaX (vivas π t z) (filasRuta π t) x,
      l ∈ enumera (atomos n (vivas π t z)) a := by
    by_cases hy : ∃ i, l ∈ cuatro i (x i)
    · obtain ⟨i,hi⟩ := hy
      have hi' : i ∈ (filasRuta π t)ᶜ := by
        apply mem_compl.mpr
        intro hai
        rw [hf i hai] at hi
        exact (mem_sdiff.mp (mem_sdiff.mp hl).1).2 (mem_biUnion.mpr ⟨i,hai,hi⟩)
      obtain ⟨a,ha,he⟩ := huecoDeFila h hf hi'
      exact ⟨a,ha,he.symm ▸ hi⟩
    · have hv : 2*n ≤ l := by
        by_contra! hlt
        apply hy
        by_cases hln : l < n
        · let i : Fin n := ⟨l,hln⟩
          exact ⟨i,(filasOriginales _ _ i).mpr rfl⟩
        · let c : Fin n := ⟨l-n,by omega⟩
          obtain ⟨i,hi⟩ := x.surjective c
          refine ⟨i,?_⟩
          rw [show l = n+c.val by dsimp [c]; omega]
          exact (colOriginal _ _ c).mpr hi.symm
      obtain ⟨a,ha⟩ := fq_atomoVac hl hv (mem_range.mp (caben _ _ _ hl))
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨l,ha,not_exists.mp hy⟩⟩,by rw [ha]; exact mem_singleton_self _⟩
  obtain ⟨a,ha,he⟩ := ex
  apply card_eq_one.mpr
  refine ⟨a,?_⟩
  ext b
  rw [mem_filter,reduce_mem,mem_singleton]
  constructor
  · intro hb
    apply enum_iny
    exact elegidaUnica h (mem_filter.mp hb.1).2 (mem_filter.mp ha).2 hb.2 he
  · rintro rfl
    exact ⟨ha,he⟩

theorem celdasDeCubierta (ht : t ≤ n) {x : OrdenFila n} (h : ReinasExistencia.Legal x)
    (hf : ∀ i ∈ filasRuta π t, x i = z i) :
    ((cubiertaX (vivas π t z) (filasRuta π t) x).filter
      (fun a => (inc n (vivas π t z) a).card = 4)).card = n-t := by
  let L := vivas π t z
  let I := filasRuta π t
  let T := (cubiertaX L I x).filter (fun a => (inc n L a).card = 4)
  have he : T.image (enumera (atomos n L)) = Iᶜ.image (fun i => cuatro i (x i)) := by
    ext S
    constructor
    · intro hs
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      obtain ⟨hb,h4⟩ := mem_filter.mp ha
      rcases (mem_filter.mp hb).2 with ⟨i,hi,hi'⟩|⟨l,hl,_⟩
      · exact mem_image.mpr ⟨i,hi,hi'.symm⟩
      · have h1 := fq_cardUno hl
        omega
    · intro hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      obtain ⟨a,ha,he⟩ := huecoDeFila h hf hi
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,
        (soporte n L a).2.2.mpr ⟨i,x i,he⟩⟩,he⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ (enum_iny _),
    card_image_of_injective _ (fun _ _ e => (cuatroIgual e).1),card_compl,
    Fintype.card_fin,show I.card=t from tarjetaRuta π ht] at hc
  exact hc

theorem dobleCuentaX {L : Finset ℕ} (X : Finset (Ind n L))
    (h : ∀ i, (X.filter (fun a => i ∈ inc n L a)).card = 1) :
    L.card = X.card + 3*(X.filter (fun a => (inc n L a).card = 4)).card := by
  have hu (a) : (inc n L a).card = 1 + (if (inc n L a).card = 4 then 3 else 0) := by
    rcases fq_tipo n L a with ⟨ha,_⟩|⟨ha,_⟩ <;> simp [ha]
  have he (a) : ∑ i, (if i ∈ inc n L a then 1 else 0 : ℕ) = (inc n L a).card := by
    rw [← sum_filter]
    simp
  calc
    _ = ∑ _ : Fin L.card, (1:ℕ) := by simp
    _ = ∑ i, ∑ a ∈ X, (if i ∈ inc n L a then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,h,Nat.cast_one]
    _ = ∑ a ∈ X, (inc n L a).card := by rw [sum_comm]; simp_rw [he]
    _ = _ := by
      rw [sum_congr rfl (fun a _ => hu a)]
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
      simp [Nat.mul_comm]

theorem recuperaCubierta {x y : OrdenFila n} (h : ReinasExistencia.Legal x)
    (hf : ∀ i ∈ filasRuta π t, x i = z i) (hy : ∀ i ∈ filasRuta π t, y i = z i)
    (he : cubiertaX (vivas π t z) (filasRuta π t) x =
      cubiertaX (vivas π t z) (filasRuta π t) y) : x = y := by
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ filasRuta π t
  · exact (hf i hi).trans (hy i hi).symm
  obtain ⟨a,ha,he'⟩ := huecoDeFila h hf (mem_compl.mpr hi)
  rw [he] at ha
  rcases (mem_filter.mp ha).2 with ⟨k,_,hk⟩|⟨l,hl,_⟩
  · obtain ⟨e,u⟩ := cuatroIgual (he'.symm.trans hk)
    exact u.trans (congrArg y e.symm)
  · have h4 := cardCuatro i (x i)
    rw [← he',hl,card_singleton] at h4
    omega

theorem listaFisica {n : ℕ} (hn : 0 < n) (π : OrdenFila n) (t : ℕ) (ht : t < n)
    (z : Posicion n) (hz : ParcialLegal π t z) (hq : 0 < terminan (filasRuta π t) z) :
    let L := vivas π t z
    ∃ (M : ℕ) (F : Finset (Finset (Ind n L))), 0 < M ∧ n-t ≤ M ∧ M ≤ 6*n ∧
      L.card = M + 3*(n-t) ∧ (F.card:ℝ) = terminan (filasRuta π t) z ∧
      ∀ X ∈ F, X.card=M ∧ (X.filter (fun e => (inc n L e).card=4)).card=n-t ∧
      ∀ j, (X.filter (fun e => j ∈ inc n L e)).card=1 := by
  clear hn hz
  let L := vivas π t z
  let I := filasRuta π t
  let A := (soluciones n).filter (fun x => ∀ i ∈ I, x i = z i)
  have legal {x : OrdenFila n} (h : x ∈ A) : ReinasExistencia.Legal x :=
    (mem_filter.mp (mem_filter.mp h).1).2
  have fija {x : OrdenFila n} (h : x ∈ A) : ∀ i ∈ filasRuta π t, x i = z i :=
    (mem_filter.mp h).2
  let F := A.image (cubiertaX L I)
  have hf : (F.card:ℝ) = terminan I z := by
    have hin : Set.InjOn (cubiertaX L I) (↑A : Set (OrdenFila n)) := by
      intro x hx y hy he
      exact recuperaCubierta (legal hx) (fija hx) (fija hy) he
    exact congrArg (Nat.cast : ℕ → ℝ) (card_image_of_injOn hin)
  have hu (X) (hX : X ∈ F) : L.card = X.card + 3*(n-t) ∧
      (X.filter (fun e => (inc n L e).card=4)).card=n-t ∧
      ∀ j, (X.filter (fun e => j ∈ inc n L e)).card=1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    have h1 := cubiertaUno (legal hx) (fija hx)
    have h4 := celdasDeCubierta ht.le (legal hx) (fija hx)
    exact ⟨by rw [dobleCuentaX _ h1,h4],h4,h1⟩
  have hpos : 0 < (F.card:ℝ) := hf.symm ▸ hq
  obtain ⟨X,hX⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨he,h4,_⟩ := hu X hX
  have hs : n-t ≤ X.card := h4.ge.trans (card_filter_le X _)
  have h6 : L.card ≤ 6*n := seis _ _ _
  refine ⟨X.card,F,by omega,hs,by omega,he,hf,?_⟩
  intro Y hY
  obtain ⟨hey,hy⟩ := hu Y hY
  exact ⟨by omega,hy⟩

end
end ReinasTramo
