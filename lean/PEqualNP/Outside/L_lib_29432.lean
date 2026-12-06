import Mathlib.Data.Tree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_29432_aux

abbrev V := Fin 20
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[1, 9], [2, 11], [3, 12], [4, 13], [5, 15], [6, 16], [7, 17], [8, 18], [0, 1], [1, 10], [1, 2], [2, 3], [3, 4], [4, 14], [4, 5], [5, 6], [6, 7], [7, 8], [8, 19], [0, 8]]

def initial : Domain := fun v =>
  ([1048060, 1046521, 1044467, 1040359, 1015759, 982943, 917311, 786047, 1048316, 1047037, 1047545, 1046515, 1044455, 1023983, 1032143, 1015711, 982847, 917119, 261887, 524030] : List ℕ).getD v 0

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := (List.finRange 20).all fun v =>
  if s.testBit v then (base.getD v []).any s.testBit || ((d v &&& s) == d v) else true

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 10 && q.testBit 16 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

abbrev CertificateTree := BinaryTree ((ℕ × ℕ) ⊕ (V × ℕ))

def leaf (p q : ℕ) : CertificateTree := .node (.inl (p,q)) .nil .nil

def fork (i : V) (s : ℕ) (l r : CertificateTree) : CertificateTree := .node (.inr (i,s)) l r

def check : CertificateTree → Domain → Bool
  | .nil, _ => false
  | .node (.inl (p,q)) _ _, d => good d p q
  | .node (.inr (i,s)) l r, d => check l (narrow d i s) && check r (narrow d i (1048575 ^^^ s))

set_option maxRecDepth 10000 in
def cert : CertificateTree :=
(fork 9 879273
(leaf 169302 879273)
(fork 17 955989
(leaf 955989 92586)
(fork 15 825237
(leaf 825237 223338)
(fork 19 878762
(leaf 169813 878762)
(fork 0 878761
(leaf 169814 878761)
(fork 18 354986
(leaf 693589 354986)
(fork 4 792469
(leaf 792469 256106)
(fork 6 824917
(leaf 824917 223658)
(fork 16 617259
(fork 18 431316
(leaf 431316 617259)
(fork 16 747818
(leaf 300757 747818)
(fork 19 955604
(leaf 955604 92971)
(leaf 169301 879274))))
(fork 8 169812
(leaf 169812 878763)
(fork 12 792453
(leaf 792453 256122)
(fork 7 92842
(leaf 955733 92842)
(fork 5 552747
(fork 18 495828
(leaf 552747 495828)
(fork 19 1020116
(fork 5 28459
(leaf 28459 1020116)
(fork 7 234197
(fork 9 234197
(leaf 814378 234197)
(fork 17 195710
(leaf 195710 852865)
(leaf 815019 233556)))
(fork 14 518602
(leaf 529973 518602)
(fork 13 502218
(leaf 546357 502218)
(fork 11 510418
(leaf 538157 510418)
(fork 10 814761
(leaf 814761 233814)
(fork 14 28431
(fork 19 1020144
(leaf 28431 1020144)
(fork 10 169809
(leaf 169809 878766)
(fork 9 496593
(leaf 551982 496593)
(fork 14 28427
(leaf 28427 1020148)
(fork 1 1020915
(leaf 27660 1020915)
(fork 0 1020401
(leaf 28174 1020401)
(fork 11 1022963
(leaf 25612 1022963)
(fork 3 494539
(leaf 554036 494539)
(fork 3 873133
(leaf 175442 873133)
(leaf 3082 1045493))))))))))
(fork 1 508370
(leaf 540205 508370)
(fork 3 494026
(leaf 554549 494026)
(fork 2 812709
(leaf 812709 235866)
(fork 8 516592
(fork 3 531983
(leaf 531983 516592)
(fork 8 508400
(fork 13 540175
(leaf 540175 508400)
(fork 8 512980
(leaf 535595 512980)
(leaf 556559 492016)))
(leaf 177492 871083)))
(fork 8 498140
(fork 1 550435
(leaf 550435 498140)
(fork 1 496082
(leaf 552493 496082)
(fork 8 171348
(leaf 171348 877227)
(fork 11 552483
(leaf 552483 496092)
(leaf 550445 498130)))))
(fork 17 196223
(leaf 196223 852352)
(leaf 802735 245840))))))))))))))
(fork 5 552490
(fork 0 496085
(leaf 552490 496085)
(fork 5 27690
(leaf 27690 1020885)
(fork 14 518603
(leaf 529972 518603)
(fork 7 233684
(leaf 814891 233684)
(fork 13 502219
(leaf 546356 502219)
(fork 11 510419
(leaf 538156 510419)
(fork 1 508371
(leaf 540204 508371)
(fork 3 494027
(leaf 554548 494027)
(fork 10 814761
(leaf 814761 233814)
(fork 2 812709
(leaf 812709 235866)
(fork 19 879274
(leaf 169301 879274)
(fork 9 492529
(fork 14 556046
(leaf 556046 492529)
(fork 13 539662
(leaf 539662 508913)
(fork 3 531470
(leaf 531470 517105)
(fork 16 102452
(leaf 946123 102452)
(fork 16 518922
(leaf 529653 518922)
(fork 8 1020404
(leaf 28171 1020404)
(fork 10 192328
(leaf 192328 856247)
(fork 10 554552
(fork 2 494023
(leaf 554552 494023)
(fork 1 525859
(leaf 525859 522716)
(fork 1 504275
(leaf 544300 504275)
(fork 11 1022451
(leaf 26124 1022451)
(fork 11 3587
(fork 8 1044988
(leaf 3587 1044988)
(leaf 26123 1022452))
(leaf 542252 506323))))))
(fork 1 525859
(leaf 525859 522716)
(fork 1 504275
(leaf 544300 504275)
(fork 11 1022451
(leaf 26124 1022451)
(fork 11 3587
(fork 8 1044988
(leaf 3587 1044988)
(leaf 26123 1022452))
(leaf 542252 506323)))))))))))))
(fork 5 551978
(leaf 551978 496597)
(fork 8 1040848
(fork 3 7727
(leaf 7727 1040848)
(fork 8 1032656
(fork 13 15919
(leaf 15919 1032656)
(leaf 22068 1026507))
(leaf 177492 871083)))
(fork 8 498140
(fork 1 550435
(leaf 550435 498140)
(fork 1 1020371
(leaf 28204 1020371)
(fork 12 883365
(leaf 165210 883365)
(fork 8 1022420
(leaf 26155 1022420)
(fork 11 552483
(leaf 552483 496092)
(leaf 26156 1022419))))))
(leaf 556559 492016))))))))))))))))
(fork 7 233684
(leaf 814891 233684)
(fork 19 879274
(leaf 169301 879274)
(fork 14 814218
(leaf 814218 234357)
(fork 2 821157
(fork 17 227418
(leaf 821157 227418)
(fork 2 788357
(leaf 788357 260218)
(fork 4 883611
(leaf 164964 883611)
(fork 15 851871
(leaf 851871 196704)
(fork 13 802703
(leaf 802703 245872)
(fork 3 794511
(leaf 794511 254064)
(fork 6 27754
(fork 9 1020821
(leaf 27754 1020821)
(fork 0 1020309
(leaf 28266 1020309)
(fork 14 883595
(leaf 164980 883595)
(fork 1 1020819
(fork 6 27756
(leaf 27756 1020819)
(leaf 38487 1010088))
(fork 10 552681
(fork 16 495894
(leaf 552681 495894)
(fork 6 552553
(fork 10 552553
(leaf 552553 496022)
(leaf 263809 784766))
(leaf 38487 1010088)))
(fork 5 27946
(leaf 27946 1020629)
(leaf 34341 1014234)))))))
(fork 16 234261
(fork 9 234261
(leaf 814314 234261)
(fork 0 233749
(leaf 814826 233749)
(fork 10 814825
(leaf 814825 233750)
(fork 14 883595
(leaf 164980 883595)
(fork 11 790467
(leaf 790467 258108)
(fork 5 27946
(leaf 27946 1020629)
(leaf 34341 1014234)))))))
(fork 14 883595
(leaf 164980 883595)
(fork 5 34341
(leaf 34341 1014234)
(fork 9 1020629
(leaf 27946 1020629)
(leaf 195710 852865))))))))))))
(fork 5 27946
(fork 9 1020629
(leaf 27946 1020629)
(fork 17 195710
(leaf 195710 852865)
(leaf 815019 233556)))
(fork 13 1026506
(leaf 22069 1026506)
(fork 11 1034706
(leaf 13869 1034706)
(fork 1 1032658
(leaf 15917 1032658)
(fork 3 1018314
(leaf 30261 1018314)
(fork 10 814761
(leaf 814761 233814)
(fork 8 1040848
(fork 3 7727
(leaf 7727 1040848)
(fork 8 1032656
(leaf 15919 1032656)
(leaf 19499 1029076)))
(fork 14 1042890
(leaf 5685 1042890)
(fork 8 1022428
(fork 1 26147
(leaf 26147 1022428)
(fork 1 1020370
(leaf 28205 1020370)
(fork 8 1022932
(leaf 25643 1022932)
(fork 11 28195
(leaf 28195 1020380)
(leaf 26157 1022418)))))
(leaf 32271 1016304)))))))))))))))))
(fork 5 37940
(fork 14 1010635
(leaf 37940 1010635)
(fork 13 994251
(leaf 54324 994251)
(fork 3 986059
(leaf 62516 986059)
(fork 11 986051
(leaf 62524 986051)
(fork 9 1016817
(fork 14 31758
(leaf 31758 1016817)
(fork 5 5172
(leaf 5172 1043403)
(fork 13 15374
(leaf 15374 1033201)
(fork 9 984001
(leaf 64574 984001)
(fork 15 60938
(fork 0 987637
(leaf 60938 987637)
(fork 19 987380
(leaf 61195 987380)
(fork 18 463092
(leaf 585483 463092)
(fork 1 988147
(fork 15 60428
(leaf 60428 988147)
(leaf 38423 1010152))
(fork 8 987636
(leaf 60939 987636)
(fork 7 200948
(leaf 847627 200948)
(fork 10 192328
(leaf 192328 856247)
(fork 10 820385
(leaf 820385 228190)
(fork 3 7182
(leaf 7182 1041393)
(fork 9 988149
(leaf 60426 988149)
(fork 4 163166
(leaf 163166 885409)
(fork 15 912009
(leaf 136566 912009)
(leaf 38423 1010152)))))))))))))
(fork 6 28010
(leaf 28010 1020565)
(leaf 982975 65600)))))))
(fork 1 1016819
(fork 14 31756
(leaf 31756 1016819)
(leaf 191818 856757))
(fork 14 191818
(leaf 191818 856757)
(fork 0 1016305
(leaf 32270 1016305)
(fork 11 167282
(leaf 167282 881293)
(fork 8 1016304
(leaf 32271 1016304)
(fork 19 1016048
(leaf 32527 1016048)
(fork 18 491760
(leaf 556815 491760)
(fork 12 881317
(leaf 167258 881317)
(fork 7 229616
(leaf 818959 229616)
(fork 2 788103
(leaf 788103 260472)
(fork 13 175434
(leaf 175434 873141)
(fork 1 181586
(leaf 181586 866989)
(fork 12 1020901
(fork 4 27674
(leaf 27674 1020901)
(fork 4 987797
(fork 6 60778
(leaf 60778 987797)
(leaf 950159 98416))
(fork 12 1020581
(fork 6 27994
(leaf 27994 1020581)
(leaf 950159 98416))
(fork 15 191770
(leaf 191770 856805)
(leaf 159082 889493)))))
(fork 8 1040888
(leaf 7687 1040888)
(fork 17 254072
(leaf 794503 254072)
(fork 1 877227
(leaf 171348 877227)
(fork 6 123000
(leaf 925575 123000)
(fork 2 167252
(leaf 167252 881323)
(fork 10 171864
(leaf 171864 876711)
(fork 12 5635
(leaf 5635 1042940)
(fork 14 27660
(leaf 27660 1020915)
(fork 5 33852
(leaf 33852 1014723)
(fork 10 818849
(leaf 818849 229726)
(fork 2 1018356
(leaf 30219 1018356)
(fork 3 5675
(leaf 5675 1042900)
(fork 3 1018316
(leaf 30259 1018316)
(fork 2 1026548
(leaf 22027 1026548)
(fork 13 13867
(leaf 13867 1034708)
(leaf 11276 1037299))))))))))))))))))))))))))))))))))
(fork 16 102452
(fork 14 946123
(leaf 946123 102452)
(fork 13 929739
(leaf 929739 118836)
(fork 3 921547
(leaf 921547 127028)
(fork 11 921539
(leaf 921539 127036)
(fork 1 919491
(leaf 919491 129084)
(fork 2 921543
(fork 16 127032
(leaf 921543 127032)
(fork 10 956369
(leaf 956369 92206)
(fork 2 788357
(leaf 788357 260218)
(fork 5 814761
(fork 10 814761
(leaf 814761 233814)
(fork 11 235858
(leaf 812717 235858)
(fork 14 256330
(leaf 792245 256330)
(fork 9 1016817
(leaf 31758 1016817)
(fork 0 1016305
(leaf 32270 1016305)
(fork 8 1016304
(leaf 32271 1016304)
(fork 1 1016819
(leaf 31756 1016819)
(fork 19 1016048
(leaf 32527 1016048)
(fork 9 914105
(leaf 134470 914105)
(fork 3 856717
(leaf 191858 856717)
(fork 18 491760
(leaf 556815 491760)
(fork 6 127096
(fork 2 921479
(leaf 921479 127096)
(fork 15 195866
(leaf 195866 852709)
(leaf 159074 889501)))
(fork 12 1012389
(leaf 36186 1012389)
(fork 6 40519
(fork 8 1008056
(leaf 40519 1008056)
(fork 2 134468
(leaf 134468 914107)
(leaf 1543 1047032)))
(fork 2 921223
(fork 8 127352
(leaf 921223 127352)
(fork 1 1008299
(leaf 40276 1008299)
(leaf 38226 1010349)))
(fork 15 195866
(leaf 195866 852709)
(leaf 28002 1020573)))))))))))))))))
(fork 9 889813
(fork 17 158762
(leaf 158762 889813)
(fork 9 889557
(leaf 159018 889557)
(fork 6 64638
(leaf 64638 983937)
(fork 10 945833
(leaf 945833 102742)
(fork 18 457918
(leaf 457918 590657)
(fork 19 982206
(leaf 982206 66369)
(fork 15 64542
(leaf 64542 984033)
(leaf 815083 233492))))))))
(fork 6 64894
(leaf 64894 983681)
(leaf 946091 102484)))))))
(fork 10 919489
(leaf 919489 129086)
(fork 14 125258
(fork 6 125258
(leaf 923317 125258)
(leaf 5236 1043339))
(fork 9 1016817
(leaf 31758 1016817)
(fork 0 1016305
(leaf 32270 1016305)
(fork 11 1018867
(leaf 29708 1018867)
(fork 8 1016304
(leaf 32271 1016304)
(fork 5 421162
(fork 7 627413
(leaf 421162 627413)
(fork 1 1016819
(leaf 31756 1016819)
(fork 19 1016048
(leaf 32527 1016048)
(fork 5 159018
(leaf 159018 889557)
(fork 10 814633
(leaf 814633 233942)
(fork 7 758485
(leaf 290090 758485)
(fork 18 491760
(leaf 556815 491760)
(fork 2 812581
(leaf 812581 235994)
(fork 10 820785
(leaf 820785 227790)
(fork 10 816681
(leaf 816681 231894)
(fork 16 98352
(leaf 950223 98352)
(fork 12 1012517
(leaf 36058 1012517)
(fork 14 260546
(leaf 788029 260546)
(fork 9 1020913
(leaf 27662 1020913)
(fork 2 885413
(fork 4 163162
(leaf 163162 885413)
(leaf 60650 987925))
(fork 13 244170
(leaf 804405 244170)
(fork 11 187730
(leaf 187730 860845)
(fork 3 1004333
(leaf 44242 1004333)
(leaf 36042 1012533)))))))))))))))))))
(fork 10 814761
(leaf 814761 233814)
(fork 1 1016819
(leaf 31756 1016819)
(fork 19 1016048
(leaf 32527 1016048)
(fork 18 491760
(leaf 556815 491760)
(fork 2 812709
(leaf 812709 235866)
(fork 10 820913
(leaf 820913 227662)
(fork 10 816809
(leaf 816809 231766)
(fork 16 98352
(leaf 950223 98352)
(fork 12 881317
(leaf 167258 881317)
(fork 14 260418
(leaf 788157 260418)
(fork 7 233712
(leaf 814863 233712)
(fork 9 1020913
(leaf 27662 1020913)
(fork 2 885413
(fork 4 163162
(leaf 163162 885413)
(leaf 191850 856725))
(fork 13 506186
(leaf 542389 506186)
(fork 11 187730
(leaf 187730 860845)
(fork 3 873133
(leaf 175442 873133)
(leaf 167242 881333))))))))))))))))))))))))))))))
(fork 16 485674
(fork 7 562901
(leaf 562901 485674)
(fork 6 851839
(leaf 851839 196736)
(leaf 946091 102484)))
(fork 2 788357
(leaf 788357 260218)
(fork 14 125258
(fork 6 125258
(leaf 923317 125258)
(fork 14 1043339
(leaf 5236 1043339)
(fork 15 982943
(leaf 982943 65632)
(fork 9 1020821
(leaf 27754 1020821)
(fork 13 933775
(leaf 933775 114800)
(fork 0 1020309
(leaf 28266 1020309)
(fork 4 163102
(leaf 163102 885473)
(fork 11 1022867
(leaf 25708 1022867)
(fork 3 925583
(leaf 925583 122992)
(fork 5 792245
(leaf 792245 256330)
(leaf 136502 912073)))))))))))
(fork 11 231794
(fork 14 816781
(leaf 816781 231794)
(fork 9 889589
(leaf 158986 889589)
(fork 6 64638
(leaf 64638 983937)
(fork 11 104818
(leaf 943757 104818)
(fork 15 64542
(leaf 64542 984033)
(fork 5 792245
(leaf 792245 256330)
(fork 10 945833
(leaf 945833 102742)
(fork 0 889301
(fork 17 159274
(leaf 159274 889301)
(fork 0 913661
(leaf 134914 913661)
(fork 19 982718
(leaf 982718 65857)
(leaf 134915 913660))))
(fork 4 31774
(leaf 31774 1016801)
(fork 19 913660
(leaf 134915 913660)
(fork 18 389372
(leaf 659203 389372)
(fork 8 651644
(leaf 396931 651644)
(fork 8 889300
(fork 17 159275
(leaf 159275 889300)
(fork 13 802703
(leaf 802703 245872)
(fork 3 794511
(leaf 794511 254064)
(fork 13 633674
(leaf 414901 633674)
(fork 7 127228
(leaf 921347 127228)
(fork 1 643922
(leaf 404653 643922)
(fork 3 625482
(leaf 423093 625482)
(fork 15 431253
(leaf 431253 617322)
(fork 8 389500
(leaf 659075 389500)
(fork 1 788355
(leaf 788355 260220)
(fork 6 127100
(leaf 921475 127100)
(fork 9 1043081
(leaf 5494 1043081)
(fork 18 396418
(leaf 396418 652157)
(fork 19 920706
(leaf 920706 127869)
(leaf 169301 879274)))))))))))))))
(fork 10 171344
(leaf 171344 877231)
(fork 1 889587
(leaf 158988 889587)
(fork 1 419467
(leaf 419467 629108)
(leaf 421005 627570)))))))))))))))))
(fork 11 790403
(fork 17 258172
(leaf 790403 258172)
(fork 8 876968
(leaf 171607 876968)
(fork 6 127100
(leaf 921475 127100)
(fork 1 877227
(leaf 171348 877227)
(fork 14 814733
(fork 1 233842
(leaf 814733 233842)
(leaf 1026 1047549))
(fork 10 943785
(leaf 943785 104790)
(fork 9 885745
(leaf 162830 885745)
(fork 9 883373
(fork 1 165202
(leaf 165202 883373)
(fork 5 814765
(leaf 814765 233810)
(leaf 158762 889813)))
(leaf 40278 1008297)))))))))
(fork 3 788109
(leaf 788109 260466)
(fork 5 816821
(fork 3 231754
(leaf 816821 231754)
(fork 10 814761
(leaf 814761 233814)
(fork 13 239946
(leaf 808629 239946)
(fork 11 252242
(fork 13 796333
(leaf 796333 252242)
(fork 1 1033203
(leaf 15372 1033203)
(fork 9 1033201
(leaf 15374 1033201)
(fork 8 1032688
(leaf 15887 1032688)
(fork 0 1032689
(leaf 15886 1032689)
(fork 11 1035251
(leaf 13324 1035251)
(leaf 812717 235858)))))))
(leaf 808621 239954)))))
(fork 9 889813
(fork 17 158762
(leaf 158762 889813)
(fork 14 819087
(leaf 819087 229488)
(fork 9 889589
(leaf 158986 889589)
(fork 6 64638
(leaf 64638 983937)
(fork 18 457918
(leaf 457918 590657)
(fork 19 982206
(leaf 982206 66369)
(fork 15 64542
(leaf 64542 984033)
(fork 13 802703
(leaf 802703 245872)
(fork 7 195774
(leaf 195774 852801)
(fork 10 945833
(leaf 945833 102742)
(fork 4 31774
(leaf 31774 1016801)
(fork 0 889077
(leaf 159498 889077)
(fork 13 895690
(leaf 152885 895690)
(fork 11 907986
(leaf 140589 907986)
(fork 3 100682
(leaf 947893 100682)
(leaf 152877 895698))))))))))))))))
(fork 6 64894
(leaf 64894 983681)
(leaf 946091 102484)))))))))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certified : check cert initial = true := by decide +kernel

def Fits (x : V → V) (d : Domain) := ∀ v, (d v).testBit (x v) = true

theorem narrowFits {x : V → V} {d : Domain} (h : Fits x d) (i : V) (s : ℕ)
    (hs : s.testBit (x i) = true) : Fits x (narrow d i s) := by
  intro v
  by_cases e : v = i
  · subst v
    simp [narrow, Nat.testBit_and, h i, hs]
  · simpa [narrow, e] using h v

theorem extract (x : V → V) (t : CertificateTree) (d : Domain) (hf : Fits x d) (hc : check t d = true) :
    ∃ d' p q, Fits x d' ∧ good d' p q = true := by
  induction t generalizing d with
  | nil => simp [check] at hc
  | node tag l r hl hr =>
    rcases tag with ⟨p,q⟩ | ⟨i,s⟩
    · exact ⟨d,p,q,hf,hc⟩
    · obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp hc
      cases e : s.testBit (x i) with
      | true => exact hl _ (narrowFits hf i s e) hleft
      | false =>
        have full : ∀ v : V, Nat.testBit 1048575 v = true := by decide
        exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) hright

set_option maxHeartbeats 2000000 in
theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 20)
    (s : ℕ) (a : V) (ha : s.testBit a = true) (hc : closed d s = true) :
    ∃ f : ℕ → V, f 0 = a ∧ (∀ i, (f (i+1)).val ∈ M.getD (f i) []) ∧
      ∀ i, s.testBit (f i) = true := by
  unfold closed at hc
  let T := {v : V // s.testBit v = true}
  have next (v : T) : ∃ w : T, w.val.val ∈ M.getD v.val [] := by
    have hv := List.all_eq_true.mp hc v.val (List.mem_finRange _)
    simp only [v.property, ite_true, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with h | h
    · obtain ⟨w, hw, hs⟩ := List.any_eq_true.mp h
      obtain ⟨hm, hlt⟩ := hb _ _ hw
      exact ⟨⟨⟨w, hlt⟩, hs⟩, hm⟩
    · have hs : (d v.val &&& s).testBit (x v.val) = true := by rw [h]; exact hd _
      rw [Nat.testBit_and, hd _, Bool.true_and] at hs
      exact ⟨⟨x v.val, hs⟩, hx _⟩
  let f : ℕ → T := Nat.rec ⟨a, ha⟩ (fun _ v => (next v).choose)
  exact ⟨fun i => (f i).val, rfl, fun i => (next (f i)).choose_spec, fun i => (f i).property⟩

end PEqualNP.Outside.L_lib_29432_aux

open PEqualNP.Outside.L_lib_29432_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_29432 : (let N : List (List ℕ) := [[1, 9], [2, 11], [3, 12], [4, 13], [5, 15], [6, 16], [7, 17], [8, 18], [0, 1], [1, 10], [1, 2], [2, 3], [3, 4], [4, 14], [4, 5], [5, 6], [6, 7], [7, 8], [8, 19], [0, 8]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 20 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
  have initialOK : ∀ v w : V, (base.getD v []).toFinset.card ≤ 2 → w ≠ v → w.val ∉ base.getD v [] → (initial v).testBit w = true := by
    decide +kernel
  have extra (v : V) : ∃ w : V, w.val ∈ M.getD v [] ∧ (initial v).testBit w = true := by
    obtain ⟨_, hb, hc⟩ := h v v.isLt
    by_cases small : (base.getD v []).toFinset.card ≤ 2
    case neg =>
      have known : ∀ u : V, ¬ (base.getD u []).toFinset.card ≤ 2 →
          ∃ w : V, w.val ∈ base.getD u [] ∧ (initial u).testBit w = true := by decide +kernel
      obtain ⟨w, mem, ok⟩ := known v small
      exact ⟨w, (h v v.isLt).1 _ mem, ok⟩
    have ex : ∃ w ∈ M.getD v [], w ∉ base.getD v [] := by
      by_contra! hn
      have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
        intro w hw
        exact List.mem_toFinset.mpr (hn w (List.mem_toFinset.mp hw))
      have := Finset.card_le_card sub
      omega
    obtain ⟨w, hw, hn⟩ := ex
    obtain ⟨hlt, hne⟩ := hb _ hw
    exact ⟨⟨w, hlt⟩, hw, initialOK v _ small (fun e => hne (congrArg Fin.val e)) hn⟩
  let x := fun v => (extra v).choose
  obtain ⟨d, p, q, hd, hg⟩ := extract x cert initial (fun v => (extra v).choose_spec.2) certified
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hp,hq⟩,hne⟩,hcp⟩,hcq⟩ := hg
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 20 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 10 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 16 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
